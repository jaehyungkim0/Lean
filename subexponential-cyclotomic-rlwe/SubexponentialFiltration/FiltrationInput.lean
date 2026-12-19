import SubexponentialFiltration.PackedTrusted
import QL.Host.Stacks.Short
import QL.Close.Format.Reading

namespace SubexponentialFiltration

open QL QL.Common QL.P01 QL.Tape QL.Machine Crypto PrimeFiltration

/-- The compiler sees only the tape words. The algebraic witness and rank
cap certify which tapes are valid instances. -/
structure FiltrationInput (k : ℕ) where
  instance' : CappedInstance k
  raw : List Word
  gives : Gives raw.length raw instance'.1.input
  large : 3 ≤ instance'.1.input.1

theorem filtrationInput_poly {k : ℕ} (sz : FiltrationInput k → ℕ) :
    Poly (fed sz (fun _ => 0) FiltrationInput.raw) fun p => p.1.instance'.1.input := by
  let Γ := fed sz (fun _ => 0) (FiltrationInput.raw (k := k))
  have input := (poly_fed (sz := sz) (L := fun _ => 0) (input := FiltrationInput.raw)).fst
  have parse : Poly Γ (fun p => BinaryTree.parse (unpack p.1.raw)) := input.val_parse
  refine parse.of_enc fun p => ?_
  have code := p.1.gives.begins
  rw [Begins,inputBits_length] at code
  exact BinaryTree.parse_eq_of_prefix code

theorem filtrationInput_size {k : ℕ} (i : FiltrationInput k) :
    leafCount i.instance'.1.input ≤ 64*i.raw.length := by
  have code :=  i.gives.begins
  rw [Begins,inputBits_length] at code
  exact (leafCount_le_length_bitsOf _).trans ((List.IsPrefix.length_le (by simpa [bitsOf_eq] using code)).trans_eq
    (length_unpack i.raw))

theorem filtrationInput_ambient {k : ℕ} (i : FiltrationInput k) :
    i.instance'.1.origin.conductor = i.instance'.1.input.1.lcm 4 := by
  rfl

end SubexponentialFiltration
