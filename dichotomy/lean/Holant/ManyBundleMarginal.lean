import Holant.ManyPort
import Holant.BundleGap

/-! Open gates give available pure arrays with one physical position per
wire incidence, regardless of the width of the gate's bundle. Once the
one-wire positive tests pass, the spectral gap induction applies to the
actual marginals of each available normalized array. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Channel Pauli Matrix
open scoped MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

abbrev PhysicalPorts (B : Bundle C) := (Σ c, B.port c) × Bool

def wireSite {B : Bundle C} (p : PhysicalPorts B) : C × Bool := (p.1.1,p.2)

def wirePlacement (B : Bundle C) (D : Type) (p : PhysicalPorts B) : Placement C D D :=
  spot D (wireSite p)

def gateKet {B : Bundle C} (M : Gate B D) (x : PhysicalPorts B → D) : ℂ :=
  M (fun c p => x (⟨c,p⟩,false)) (fun c p => x (⟨c,p⟩,true))

private def gateDoubled (B : Bundle C) (D : Type) : Bundle.Match (B.join B)
    (Assembly.ports (wirePlacement B D) Finset.univ) := fun c => {
  toFun := Sum.elim (fun p => ⟨⟨(⟨c,p⟩,false),Finset.mem_univ _⟩,⟨(),rfl⟩⟩)
    (fun p => ⟨⟨(⟨c,p⟩,true),Finset.mem_univ _⟩,⟨(),rfl⟩⟩)
  invFun p := if p.1.val.2 then .inr (cast (congrArg B.port p.2.property) p.1.val.1.2)
    else .inl (cast (congrArg B.port p.2.property) p.1.val.1.2)
  left_inv := by rintro (p|p) <;> rfl
  right_inv := by
    rintro ⟨⟨⟨⟨d,p⟩,b⟩,_⟩,⟨⟨⟩,h⟩⟩
    change d = c at h
    subst d
    cases b <;> rfl }

private def gateCrossed (B : Bundle C) (D : Type) : Bundle.Match (B.join B)
    (Assembly.ports (wirePlacement B D) Finset.univ) := fun c =>
  (Equiv.sumComm _ _).trans (gateDoubled B D c)

omit [Fintype D] [DecidableEq D] in
private theorem gateKet_array {B : Bundle C} (M : Gate B D) :
    Assembly.array (wirePlacement B D) (gateKet M) =
      Bundle.relabel (gateDoubled B D) (gateCrossed B D) (Bundle.together M Mᴴ) := by
  ext x y
  rfl

omit [DecidableEq D] in
/-- These are the original physical positions of the gate, so further
one-wire tests act on single original edge types. -/
theorem gateKet_available {A B : Bundle C} {S : Set (Gate A D)} {M : Gate B D}
    (ha : ∀ T ∈ S, OpenCone S A Tᴴ) (hM : OpenCone S B M) :
    Assembly.Available (wirePlacement B D) S (gateKet M) := by
  rw [Assembly.Available,gateKet_array]
  exact OpenCone.relabel (hM.together (hM.adjoint ha)) _ _

section Marginals

open Change
variable [Nonempty D] {I : Type} [Fintype I] [DecidableEq I]
    {A : Bundle C} {S : Set (Gate A D)} (p : I → C × Bool)
    {f : (I → D) → ℂ}

private theorem normalized_matched {X Y : Type} [Fintype X] [Fintype Y]
    {R : Channel.Op (X × Y)} (h : Reader.Pass R) (hp : R.PosSemidef) (ht : trace R = 1) :
    Matched R := by
  have hn : R ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨c,_,M,he⟩ := h hp hn
  have hc : trace (c • R) = 1 := by rw [← he,Channel.Blocks.rho_trace]
  rw [Matrix.trace_smul,smul_eq_mul,ht,mul_one] at hc
  exact ⟨M,by simpa only [hc,one_smul] using he⟩

private theorem reduced_empty (hf : NormOne (D := fun _ : I => D) f) :
    reduced f (Change.Bundle.view (fun _ : I => D) ∅) = 1 := by
  have ht := reduced_trace f (Change.Bundle.view (fun _ : I => D) ∅) hf
  let : IsEmpty ((↑(∅ : Finset I)) : Type) := ⟨fun x => Finset.notMem_empty x.val x.property⟩
  rw [Matrix.trace,Fintype.sum_unique] at ht
  ext x y
  rw [Subsingleton.elim x default,Subsingleton.elim y default, Matrix.one_apply_eq]
  exact ht

/-- One-physical-wire tests on the available marginals suffice for the
product bound on any bundle of their positions. -/
theorem available_bundle_gap
    (hf : Assembly.Available (fun i => spot D (p i)) S f)
    (hn : NormOne (D := fun _ : I => D) f)
    (hspot : ∀ (i : I) {Y : Type} [Fintype Y] (Q : Placement C D Y)
      {R : Channel.Op (D × Y)}, ((spot D (p i)).pair Q).Allows S R → Reader.Pass R)
    (w : I → ℂ) (hw : ∀ i, 0 ≤ w i)
    (hgap : ∀ i, let ρ := reduced f (Change.Bundle.one (fun _ : I => D) i); w i • ρ ≤ ρ * ρ)
    (s : Finset I) : let ρ := reduced f (Change.Bundle.view (fun _ : I => D) s)
      (∏ i ∈ s, w i) • ρ ≤ ρ * ρ := by
  apply bundle_square_gap (fun t => reduced f (Change.Bundle.view (fun _ : I => D) t))
    (fun i => reduced f (Change.Bundle.one (fun _ : I => D) i)) w (reduced_empty (f := f) hn) hw hgap _ s
  intro t i hi
  let X := Change.Bundle.one (fun _ : I => D) i
  let Y := Change.Bundle.view (fun _ : I => D) t
  let dis : Disjoint {i} t := by simpa using hi
  let join : insert i t = {i} ∪ t := by simp
  let Z := X.pair Y dis join
  have hl := (Assembly.single (fun i => spot D (p i)) i).pair
    (Assembly.view (fun i => spot D (p i)) t) dis join
  refine ⟨reduced f Z, normalized_matched (hspot i _ (hl.marginal hf)) (reduced_psd f Z)
    (reduced_trace f Z hn), reduced_left f X Y dis join,reduced_right f X Y dis join,?_⟩
  ext a b
  exact reduced_map f (Change.Bundle.view (fun _ : I => D) (insert i t)) Z
    (splitAssignment i t hi) (fun _ => rfl) a b

end Marginals
end Holant.Many
