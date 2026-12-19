"""Materialize the Linnik dependency from its pinned upstream sources for Lean 4.34."""
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
from tempfile import NamedTemporaryFile
from urllib.request import urlopen
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent
COMMIT = "e50d09817ad81469f737e8f637561e6ccf86c670"
RAW = f"https://raw.githubusercontent.com/leanprover-community/riemann-hypothesis/{COMMIT}/src/"
PSI = "Formalism.SharpRestriction.GlobalSchurBounds.GeneralLinearActions.FiltrationCocycleLiftCriterion"


def adapt(module, source):
    """Trim unrelated imports and update the affected mathlib lemma applications."""
    short = module.rsplit(".", 1)[-1]
    if module == PSI:
        def paragraph(start):
            return source.split(start, 1)[1].split("\n\n", 1)[0]
        namespace = "Formalism.MainNotions.GlobalTheoryTheory"
        return (f"import Mathlib\nnoncomputable section\nnamespace {namespace}\n"
                + "open scoped Classical\nabbrev abelian₂" + paragraph("abbrev abelian₂")
                + "\ndef psi0 " + paragraph("def psi0 ") + f"\nend {namespace}\n")
    if short == "GaussSumMulGaussSumInvOfIsPrimitive":
        return ("import Mathlib\nopen NumberField IsDedekindDomain Finset\n\n"
                + source[source.index("namespace GlobalTheory.GaussInt"):])
    source = source.replace("import Formalism.SharpRestriction.InertJacobiLevels.AsmIface\n", "")
    source = source.replace(" Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab", "")
    if short == "Linnik":
        source = source.replace("import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.PrimesAPIntervalOfPrimesRel\n", "")
    if "GlobalTheoryTheory." in source and f"import {PSI}\n" not in source:
        source = f"import {PSI}\n" + re.sub(r"(?<![\w.])GlobalTheoryTheory\.", "Formalism.MainNotions.GlobalTheoryTheory.", source)
    if short == "ArithmeticLargeSieveOneResidueClassPerPrime":
        source = source.replace("Nat.Coprime.mul ?_ ?_", "Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩")
    if short == "ExistsInterpolationExteriorSmallCoeffs":
        source = source.replace("Finset.prod_le_one (", "Finset.prod_le_one₀ (")
    if short in {"IteratedDerivLogDerivDirichletLViaNearbyZeros", "TuranSecondMainTheoremPowerSumsUnitCoefficients"}:
        source = source.replace("Finset.prod_le_prod (", "Finset.prod_le_prod₀ (")
    if short == "NegReLogDerivPrincipalLFunctionLe":
        source = source.replace("logDeriv_mul (f :=", "logDeriv_fun_mul (f :=")
        source = source.replace("logDeriv_prod (f :=", "logDeriv_fun_prod (f :=")
    if short == "NormOneSubConjMul":
        source = source.replace("      rw [logDeriv_mul", "      change logDeriv ((fun z => ∏ w ∈ S, (z - w) ^ m w) * g) z = _\n      rw [logDeriv_mul")
        source = source.replace("rw [logDeriv_prod (f :=", "rw [logDeriv_fun_prod (f :=")
    return source


def write_changed(path, data):
    if path.exists() and path.read_bytes() == data:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as temp:
        temp.write(data)
    os.replace(temp.name, path)


def prepare(item):
    module, digest = item
    name = module.replace(".", "/") + ".lean"
    cache = ROOT / ".lake/upstream" / name
    data = cache.read_bytes() if cache.exists() else b""
    if hashlib.sha256(data).hexdigest() != digest:
        with urlopen(RAW + quote(name), timeout=90) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Upstream source hash mismatch for {module}")
        write_changed(cache, data)
    write_changed(ROOT / ".lake/src" / name, adapt(module, data.decode()).encode())


if __name__ == "__main__":
    locked = json.loads((ROOT / "sources.json").read_text())
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(prepare, locked.items()))
