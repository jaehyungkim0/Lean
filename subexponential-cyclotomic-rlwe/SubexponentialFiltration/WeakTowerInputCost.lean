import SubexponentialFiltration.WeakTowerProgram

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

theorem chooseBlock_polyU {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    PolyU Γ fun i => chooseBlock (n i) := by
  let lg := (QL.Poly.const 2).un_clog ((Poly.un_const 2).un_mul hn).toPoly
  apply PolyU.of_le (hn.toPoly.nat_min ((hn.toPoly.nat_mul lg.toPoly).nat_sqrt.nat_add (QL.Poly.const 1))) hn
  exact fun _ => min_le_left ..

theorem weakTowerOrigin_fields_poly {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin}
    (h : Poly Γ x) :
    (PolyU Γ fun i => (x i).conductor) ∧
    (PolyU Γ fun i => ((x i).primitive.powerBasis ℚ).dim) ∧
    (PolyU Γ fun i => weakTowerDegree (x i)) ∧
    (Poly Γ fun i => (x i).coordinates (weakTowerStage (x i))) ∧
    (Poly Γ fun i => (x i).multiplication (weakTowerStage (x i))) ∧
    (Poly Γ fun i => (x i).unit (weakTowerStage (x i))) := by
  have data : Poly Γ fun i => weakTowerOriginData (x i) := h.of_enc (fun _ => rfl)
  have hp : PolyU Γ fun i => (x i).conductor := data.fst
  let : ∀ i, NeZero (x i).conductor := fun _ => inferInstance
  have hg : Poly Γ fun i => (x i).exponents := data.snd
  have j : Poly Γ fun i => weakTowerStage (x i) := (QL.Poly.const 2).nat_log hp.toPoly
  have tab := writtenTowerTables_poly hp j hg
  have hN : PolyU Γ fun i => ((x i).primitive.powerBasis ℚ).dim :=
    (Poly.un_totient hp).congr (fun i => congrArg UnaryNumber.mk (x i).ambientDimension.symm)
  have dimension : PolyU Γ fun i => writtenTowerDimension (x i).conductor (weakTowerStage (x i)) (x i).exponents := by
    simpa only [Enumeration.card_eq,Fintype.card_fin] using tab.fst.snd.snd.enum_of_fun.enumCard
  have hn := dimension.congr (fun i => congrArg UnaryNumber.mk ((x i).index_succ (weakTowerStage (x i))).symm)
  refine ⟨hp,hN,hn,?_,?_,?_⟩
  · apply Poly.lam (PolyEnum.fin hN)
    apply Poly.lam (PolyEnum.fin hn.weaken)
    exact ((tab.fst.fst.weaken.weaken.app (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var))
  · apply Poly.lam (PolyEnum.fin hn)
    apply Poly.lam (PolyEnum.fin hn.weaken)
    apply Poly.lam (PolyEnum.fin hn.weaken.weaken)
    exact ((tab.fst.snd.fst.weaken.weaken.weaken.app (Poly.fin_cast Poly.var.weaken.weaken)).app
      (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  · apply Poly.lam (PolyEnum.fin hn)
    exact tab.fst.snd.snd.weaken.app (Poly.fin_cast Poly.var)

theorem weakTowerOrigin_size {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin}
    (h : PolyU Γ fun i => (x i).conductor) :
    PBd Γ fun i => leafCount (x i) := by
  have small : Small Γ (fun _ => List ℕ)
      (fun i l => l.length ≤ (x i).conductor ∧ ∀ a ∈ l, a ≤ (x i).conductor) :=
    (Small.nat_le h.toPoly).list h.bd
  have factors (i : Γ.ι) (a : ℕ) (mem : a ∈ (x i).exponents) : a ≤ (x i).conductor := by
    obtain ⟨l,eq,_⟩ := (x i).valid
    rw [← eq] at mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact (ZMod.val_lt _).le
  have list := small.leafCount_le (a := fun i => (x i).exponents) (fun i => ⟨(x i).size, factors i⟩)
  exact (h.bd.leafCount_un.add list).of_le (fun _ => le_rfl)

end SubexponentialFiltration
