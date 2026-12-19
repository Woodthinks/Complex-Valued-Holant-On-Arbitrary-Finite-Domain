import Holant.ScalarBookCharacter
import Holant.ClassicalFlowSum
import Holant.ClassicalTurnConditional
import Holant.ClassicalRouteCut

/-! The phase network on occupied empirical branches uses the classical
sector labels of the physical ports. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Channel Conditional Slot Change Assembly Cook.Directed
open Many.Local PhaseFlow Torus
open Channel.Filtration.Physical (Input)
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v, I v) ≃ C × Bool} {P : Plan pin A F} {f : Input ℂ D I}

omit [DecidableEq D] in
private theorem reverse_sector {t : N.Sources} {X : N.Profile t.val}
    {Y : N.Profile (N.σ t.val)} (hY : Y = X.reverse (t := t))
    (he : N.e t.val = Equiv.refl D) {j : X.J} {l : Y.J} (hjl : HEq j l) :
    Y.E l = (X.E j)ᵀ := by
  subst Y
  have hl : j = l := eq_of_heq hjl
  subst l
  change mirror (N.e t.val) (X.E j) = _
  rw [he]
  rfl

namespace Plan.Viewed
variable (B : P.Viewed)

def wireLabel (e : C) (b : Bool) :
    W.J (pin.symm (e,b)) ≃ W.J (headAt pin e) :=
  ((B.rename (pin.symm (e,b))).block).trans
    (Equiv.cast (congrArg (fun c => W.J (headAt pin c))
      (congrArg Prod.fst (pin.apply_symm_apply (e,b)))))

def branchNetwork (f : Input ℂ D I) :
    Network (fun e => W.J (headAt pin e)) (Occupied W f) where
  site e b := (pin.symm (e,b)).1
  label e b a := B.wireLabel e b (a.val (pin.symm (e,b)).2)

def branch (v : V) (a : Occupied W f v) : (I v → D) → ℂ :=
  Conditional.project (W.E v) (f v) a.val

omit [DecidableEq D] in
theorem branch_live (v : V) (a : Occupied W f v) : branch v a ≠ 0 := by
  rw [branch, ← Slot.Array.restore (W.grids v)]
  intro h
  have he := congrArg ((W.localChart v a.val)ᴴ *ᵥ ·) h
  have hi : (W.localChart v a.val)ᴴ * Slot.Array.chart (W.grids v) a.val = 1 :=
    (Slot.Array.grid (W.grids v)).iso a.val
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact a.property he

omit [DecidableEq D] in
theorem wire_orientation (h : Aligned N.sides pin) (c : C) :
    (∃ t : N.Sources, t.val = pin.symm (c,false) ∧ N.σ t.val = pin.symm (c,true)) ∨
    (∃ t : N.Sources, t.val = pin.symm (c,true) ∧ N.σ t.val = pin.symm (c,false)) := by
  obtain ⟨u,hu⟩ := N.sides.surjective (pin.symm (c,false))
  cases u with
  | inl t =>
    change t.val = _ at hu
    refine Or.inl ⟨t,hu,pin.injective ?_⟩
    rw [pin.apply_symm_apply]
    have ht := h t
    change pin (N.σ t.val) = ((pin t.val).1, !(pin t.val).2) at ht
    rw [hu,pin.apply_symm_apply] at ht
    rw [hu]
    exact ht
  | inr t =>
    change N.σ t.val = _ at hu
    refine Or.inr ⟨t,pin.injective ?_,hu⟩
    rw [pin.apply_symm_apply]
    have ht := h t
    change pin (N.σ t.val) = ((pin t.val).1, !(pin t.val).2) at ht
    rw [hu,pin.apply_symm_apply] at ht
    have hfst : (pin t.val).1 = c := congrArg Prod.fst ht.symm
    have hsnd : (pin t.val).2 = true := by simpa using congrArg Prod.snd ht.symm
    exact Prod.ext hfst hsnd

omit [DecidableEq D] in
theorem aligned_mate (h : Aligned N.sides pin) (c : C) :
    N.σ (pin.symm (c,false)) = pin.symm (c,true) := by
  rcases wire_orientation (N := N) (pin := pin) h c with ⟨u,h₀,h₁⟩ | ⟨u,h₀,h₁⟩
  · exact (congrArg N.σ h₀.symm).trans h₁
  · rw [← h₁,N.invol]
    exact h₀

omit [DecidableEq D] in
theorem tied_sites (h : Aligned N.sides pin) (he : ∀ q, N.e q = Equiv.refl D) :
    Tied pin (fun e => N.position (headAt pin e)) N.P := by
  have hd (e : C) (b : Bool) :
      Faces (N.position (headAt pin e)) (N.position (pin.symm (e,b))) b := by
    cases b
    · exact ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩
    let R := N.position (headAt pin e)
    have hr := N.dual (headAt pin e)
    rw [he,aligned_mate h e] at hr
    obtain ⟨t,ht⟩ := hr
    refine ⟨t,fun x y => (ht x y).trans ?_⟩
    exact congrArg R.basis (R.exit_flip x y)
  intro q
  have hh := hd (pin q).1 (pin q).2
  change Faces (N.position (headAt pin (pin q).1))
    (N.position (pin.symm (pin q))) (pin q).2 at hh
  rwa [pin.symm_apply_apply] at hh

omit [DecidableEq D] in
theorem wire_sectors (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D) (c : C)
    {j : W.J (pin.symm (c,false))} {l : W.J (pin.symm (c,true))} (hjl : HEq j l) :
    (W.item (pin.symm (c,true))).E l = ((W.item (pin.symm (c,false))).E j)ᵀ := by
  have forward (t : N.Sources) (q q' : Σ v,I v) (h₀ : t.val = q) (h₁ : N.σ t.val = q')
      (a : W.J q) (b : W.J q') (hab : HEq a b) :
      (W.item q').E b = ((W.item q).E a)ᵀ := by
    subst q q'
    exact reverse_sector (W.dual t) (he _) hab
  rcases wire_orientation (N := N) (pin := pin) h c with ⟨t,h₀,h₁⟩ | ⟨t,h₀,h₁⟩
  · exact forward t _ _ h₀ h₁ j l hjl
  · have hₜ := congrArg Matrix.transpose (forward t _ _ h₀ h₁ l j hjl.symm)
    rw [Matrix.transpose_transpose] at hₜ
    exact hₜ.symm

theorem branchNetwork_label_heq (c : C) (b : Bool) (a : Occupied W f (pin.symm (c,b)).1) :
    HEq ((B.branchNetwork f).label c b a) (a.val (pin.symm (c,b)).2) := by
  unfold branchNetwork wireLabel
  exact (cast_heq _ _).trans ((B.rename _).on_block _)

theorem branchNetwork_surjective (hs : ∀ q, SupportOf (marginal I (fun _ => D) f q)
    (N.active q)) (c : C) (b : Bool) :
    Function.Surjective ((B.branchNetwork f).label c b) := by
  intro j
  let q := pin.symm (c,b)
  obtain ⟨a,hi,ha⟩ := W.branch_at_label hs q.1 q.2 ((B.wireLabel c b).symm j)
  exact ⟨⟨a,ha⟩,(congrArg (B.wireLabel c b) hi).trans ((B.wireLabel c b).apply_symm_apply j)⟩

theorem branchNetwork_sector (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D) (c : C) (b : Bool)
    (a : Occupied W f (pin.symm (c,b)).1) :
    W.E _ (pin.symm (c,b)).2 (a.val (pin.symm (c,b)).2) =
      orient ((W.item (headAt pin c)).E ((B.branchNetwork f).label c b a)) b := by
  have hlabel := B.branchNetwork_label_heq c b a
  cases b
  · have e := eq_of_heq hlabel
    rw [e]
    rfl
  · exact wire_sectors h he c hlabel

def branchRealization (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D)
    (huniform : ∀ v (a : Occupied W f v) i, ∃ c : ℂ, c ≠ 0 ∧
      reduced (branch v a) (Change.Bundle.one (fun _ : I v => D) i) =
        c • W.E v i (a.val i)) :
    (B.branchNetwork f).Branches pin (fun e => (W.item (headAt pin e)).E) f branch where
  K v a i := W.E v i (a.val i)
  fitted x q := by
    have hq (q' : Σ v,I v) (c : C) (b : Bool) (e : pin q' = (c,b)) :
        W.E q'.1 q'.2 ((x q'.1).val q'.2) =
          orient ((W.item (headAt pin c)).E
            ((B.branchNetwork f).label c b (x ((B.branchNetwork f).site c b)))) b := by
      have hz := pin.injective ((pin.apply_symm_apply (c,b)).trans e.symm)
      rw [← hz]
      exact B.branchNetwork_sector h he c b _
    exact hq q (pin q).1 (pin q).2 rfl
  filter _ _ := rfl
  live := branch_live
  uniform := huniform

open Channel.Filtration.Local (Directions)

def correctedBranchRealization (h : Aligned N.sides pin)
    (he : ∀ q, N.e q = Equiv.refl D) (H : Physical S)
    (w z t : ∀ v, Directions (r.localDirections v))
    (hw : W.FullAt (filteredAt r w)) (hz : ∀ v, r.Corrects (w v) (z v))
    (hc : W.CompleteAt (filteredAt r w)) :
    let f := r.updated (fun v => r.adjust (w v) (z v)) t
    (B.branchNetwork f).Branches pin (fun e => (W.item (headAt pin e)).E) f branch :=
  B.branchRealization h he fun _ a i =>
    let ⟨b,hb,e⟩ := conditional_uniform A a.val H hw hz hc t i a.property
    ⟨b,hb.ne',e⟩

end Plan.Viewed
end Holant.Pauli.Sites.Selection
