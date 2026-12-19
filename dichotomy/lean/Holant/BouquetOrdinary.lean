import Holant.BouquetBlockWiring
import Holant.SixShapeRules

/-! The concrete ordinary test of a balanced bouquet supplies the
three-bundle tests on all signed placements. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Cook.Directed Channel Matrix Pauli
open scoped MatrixOrder ComplexOrder

variable {D X Y : Type} [Fintype D] [DecidableEq D]

private abbrev Ports (P : Placement Bool D X) := Σ c, P.bundle.port c

private def stateCoordinates (P : Placement Bool D X) : X ≃ (Ports P → D) :=
  P.basis.symm.trans
    ⟨fun x p => x p.1 p.2,fun x c p => x ⟨c,p⟩,fun _ => rfl,fun _ => rfl⟩

/-- The contracted list holds the logical inputs of both placements. The next
two lists are their respective logical outputs. -/
private def groupedSlots (P : Placement Bool D X) (Q : Placement Bool D Y) :
    ((Σ c, (P.pair Q).bundle.port c) × Bool) ≃ (Ports P ⊕ Ports Q) ⊕ Ports P ⊕ Ports Q where
  toFun
    | (⟨c,.inl p⟩,s) => if (if P.sign c p then !s else s) then .inl (.inl ⟨c,p⟩)
      else .inr (.inl ⟨c,p⟩)
    | (⟨c,.inr p⟩,s) => if (if Q.sign c p then !s else s) then .inl (.inr ⟨c,p⟩)
      else .inr (.inr ⟨c,p⟩)
  invFun
    | .inl (.inl ⟨c,p⟩) => (⟨c,.inl p⟩, !(P.sign c p))
    | .inl (.inr ⟨c,p⟩) => (⟨c,.inr p⟩, !(Q.sign c p))
    | .inr (.inl ⟨c,p⟩) => (⟨c,.inl p⟩, P.sign c p)
    | .inr (.inr ⟨c,p⟩) => (⟨c,.inr p⟩, Q.sign c p)
  left_inv := by
    rintro ⟨⟨c,p|p⟩,s⟩ <;> cases s
    · cases h : P.sign c p <;> simp [h]
    · cases h : P.sign c p <;> simp [h]
    · cases h : Q.sign c p <;> simp [h]
    · cases h : Q.sign c p <;> simp [h]
  right_inv := by
    rintro ((⟨c,p⟩|⟨c,p⟩)|(⟨c,p⟩|⟨c,p⟩))
    · cases h : P.sign c p <;> simp [h]
    · cases h : Q.sign c p <;> simp [h]
    · cases h : P.sign c p <;> simp [h]
    · cases h : Q.sign c p <;> simp [h]

variable [Fintype X] [Fintype Y] {T : Four D}

theorem ordinary_shape_test (hT : Directed.Ordinary T)
    (P : Placement Bool D X) (Q : Placement Bool D Y)
    {M : Op (X × Y)} (hM : Shape (starters T) (P.pair Q).bundle ((P.pair Q).encode M)) :
    Channel.Passes (M * Mᴴ) := by
  classical
  obtain ⟨W,inst,E,J,hJ,hval⟩ := hM
  choose tags htags using hJ
  let K : Block base (P.pair Q).bundle E W Label := ⟨tags,J.entry,J.exit⟩
  have hK : K.value (gate T) = (P.pair Q).encode M := by
    rw [← hval]
    ext x y
    simp only [Block.value,Matrix.of_apply,K,htags,id_eq]
  let U := P.pair Q
  let e₁ := Fintype.equivFin (Ports P)
  let e₂ := Fintype.equivFin (Ports Q)
  let e₃ := Fintype.equivFin (Ports P ⊕ Ports Q)
  let q := (groupedSlots P Q).trans (Equiv.sumCongr e₃ (Equiv.sumCongr e₁ e₂))
  obtain ⟨L,hL⟩ := expanded_test (D := D) K q
  let u := (stateCoordinates P).trans (e₁.arrowCongr (Equiv.refl D))
  let v := (stateCoordinates Q).trans (e₂.arrowCongr (Equiv.refl D))
  let w := ((stateCoordinates P).prodCongr (stateCoordinates Q)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (e₃.arrowCongr (Equiv.refl D)))
  have test := hT _ _ _ L (X × Y) X Y w u v
  let f : Marginal.Tensor (X × Y) X Y := fun z x y => M (x,y) z
  have hf : Directed.output L T w u v = f := by
    funext z x y
    let t : Directed.Ends _ _ _ → D := Sum.elim (w z) (Sum.elim (u x) (v y))
    change L.graph.eval (Directed.weight T) t = _
    rw [hL T t,hK]
    have hxy : U.basis.symm (x,y) = Bundle.merge (P.basis.symm x) (Q.basis.symm y) := rfl
    have hz : U.basis.symm z = Bundle.merge (P.basis.symm z.1) (Q.basis.symm z.2) := rfl
    have hqp (c : Bool) (p : P.bundle.port c) (s : Bool) :
        q (⟨c,.inl p⟩,s) = if (if P.sign c p then !s else s) then
          .inl (e₃ (.inl ⟨c,p⟩)) else .inr (.inl (e₁ ⟨c,p⟩)) := by
      change (Equiv.sumCongr e₃ (Equiv.sumCongr e₁ e₂))
        (if (if P.sign c p then !s else s) then .inl (.inl ⟨c,p⟩) else .inr (.inl ⟨c,p⟩)) = _
      split_ifs <;> rfl
    have hqq (c : Bool) (p : Q.bundle.port c) (s : Bool) :
        q (⟨c,.inr p⟩,s) = if (if Q.sign c p then !s else s) then
          .inl (e₃ (.inr ⟨c,p⟩)) else .inr (.inr (e₂ ⟨c,p⟩)) := by
      change (Equiv.sumCongr e₃ (Equiv.sumCongr e₁ e₂))
        (if (if Q.sign c p then !s else s) then .inl (.inr ⟨c,p⟩) else .inr (.inr ⟨c,p⟩)) = _
      split_ifs <;> rfl
    have hu (c : Bool) (p : P.bundle.port c) :
        t (.inr (.inl (e₁ ⟨c,p⟩))) = P.basis.symm x c p := by
      change stateCoordinates P x (e₁.symm (e₁ ⟨c,p⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    have hv (c : Bool) (p : Q.bundle.port c) :
        t (.inr (.inr (e₂ ⟨c,p⟩))) = Q.basis.symm y c p := by
      change stateCoordinates Q y (e₂.symm (e₂ ⟨c,p⟩)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    have hw (p : Ports P ⊕ Ports Q) :
        t (.inl (e₃ p)) = Sum.elim (stateCoordinates P z.1) (stateCoordinates Q z.2) p := by
      change Sum.elim (stateCoordinates P z.1) (stateCoordinates Q z.2) (e₃.symm (e₃ p)) = _
      rw [Equiv.symm_apply_apply]
    have hrows : (fun c p => t (q (⟨c,p⟩,false))) =
        flip U.sign (U.basis.symm (x,y)) (U.basis.symm z) := by
      rw [hxy,hz]
      funext c p
      rcases p with p | p
      · rw [hqp]
        cases h : P.sign c p <;>
          simp [hu,hw,stateCoordinates,Cook.Directed.flip,U,Placement.pair,Bundle.merge,h]
      · rw [hqq]
        cases h : Q.sign c p <;>
          simp [hv,hw,stateCoordinates,Cook.Directed.flip,U,Placement.pair,Bundle.merge,h]
    have hcols : (fun c p => t (q (⟨c,p⟩,true))) =
        flip U.sign (U.basis.symm z) (U.basis.symm (x,y)) := by
      rw [hxy,hz]
      funext c p
      rcases p with p | p
      · rw [hqp]
        cases h : P.sign c p <;>
          simp [hu,hw,stateCoordinates,Cook.Directed.flip,U,Placement.pair,Bundle.merge,h]
      · rw [hqq]
        cases h : Q.sign c p <;>
          simp [hv,hw,stateCoordinates,Cook.Directed.flip,U,Placement.pair,Bundle.merge,h]
    change U.encode M _ _ = _
    rw [hrows,hcols]
    exact congrArg (fun N : Op (X × Y) => N (x,y) z) (U.decode_encode M)
  rw [hf] at test
  exact (passes_choi_iff f).mpr test

omit [Fintype D] [Fintype X] [Fintype Y] in
private theorem starters_adjoint (T : Four D) {M : Gate base D} (hM : M ∈ starters T) :
    Mᴴ ∈ starters T := by
  obtain ⟨l,rfl⟩ := hM
  cases l with
  | identity => exact ⟨.identity,Matrix.conjTranspose_one.symm⟩
  | tensor b =>
    cases b
    · exact ⟨.tensor true,rfl⟩
    · exact ⟨.tensor false,(Matrix.conjTranspose_conjTranspose _).symm⟩

omit [Fintype X] [Fintype Y] in
theorem physical_of_ordinary [Nonempty D] (hb : Directed.Balanced T) (hT : Directed.Ordinary T) :
    Physical (Cook.Directed.start T) := by
  have ha : ∀ M ∈ starters T, Mᴴ ∈ starters T := fun _ h => starters_adjoint T h
  let R := Six.Rules.ofShapes (S := starters T) (⟨.identity,rfl⟩ : 1 ∈ starters T) (fun _ => ⟨()⟩) ha
  have ht : R.tests := by
    intro X Y _ _ P Q M hM
    obtain ⟨a,ha,hM⟩ := hM
    have h := ordinary_shape_test hT P Q hM
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
    exact Six.Rules.passes_of_scale (mul_ne_zero ha (star_ne_zero.mpr ha)) h
  have hP : Physical (starters T) := Six.physical_of_shape_tests _ _ _ ht
  refine ⟨Cook.Directed.start_one T,fun _ => ⟨()⟩,Cook.Directed.balanced_start hb,?_⟩
  intro X Y _ _ P Q M hM
  apply hP.positive P Q
  apply OpenCone.substitute _ hM
  rintro _ ⟨b,rfl⟩
  cases b
  · exact (one_shape (⟨.identity,rfl⟩ : (1 : Gate base D) ∈ starters T)).openCone
  · exact (one_shape (⟨.tensor false,rfl⟩ : Cook.Directed.physical T ∈ starters T)).openCone

end Holant.Bouquet
