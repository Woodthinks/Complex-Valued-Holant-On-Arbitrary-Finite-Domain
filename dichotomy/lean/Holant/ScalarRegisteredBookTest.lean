import Holant.ScalarBookRetained
import Holant.MachineRegisterPhysical
import Holant.MachineWiringPair

/-! The actual retained book row has the product test in the conjugated
registered line projectors, with any nonzero local normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart.Weyl
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D G : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i, Projective (D i) (G i))
  {U V : ∀ i, Op (D i)} {x y : (∀ i, D i) → ℂ}

theorem changed_product_test
    (hg : ProductTest (D := D) (fun i => (T i).lineProjector) x y) (hn : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1) :
    let f := Oracle.Chart.Weyl.kron U *ᵥ x
    let g := y ᵥ* Oracle.Chart.Weyl.kron V
    ProductTest (fun i => (T i).changed (U i) (V i)) f g ∧ g ⬝ᵥ f = 1 := by
  let f := Oracle.Chart.Weyl.kron U *ᵥ x
  let g := y ᵥ* Oracle.Chart.Weyl.kron V
  have h : g ⬝ᵥ f = 1 := by
    change (y ᵥ* Oracle.Chart.Weyl.kron V) ⬝ᵥ (Oracle.Chart.Weyl.kron U *ᵥ x) = 1
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Oracle.Chart.Weyl.kron_mul]
    simp only [vu,Oracle.Chart.Weyl.kron_one,Matrix.one_mulVec,hn]
  have hPair := residue_pair T (RingHom.id ℂ) (fun _ _ e => e) (RingHom.id ℂ)
    (fun z hz => (Units.mk0 z hz).isUnit) (RingHom.id ℂ) f g (show g ⬝ᵥ f ≠ 0 from h.trans_ne one_ne_zero)
    (f' := f) (g' := g) rfl rfl hg hn uv vu
    (a := 1) (b := 1) (show f = 1 • f by rw [one_smul]) (show g = 1 • g by rw [one_smul])
    (P := fun i => (T i).changed (U i) (V i))
    (fun i j => ⟨(T i).changed (U i) (V i) j,rfl,rfl⟩)
    (Q := fun i => (T i).changed (U i) (V i))
    (fun _ j => .inr ⟨j,rfl⟩)
  rwa [h,inv_one,one_smul] at hPair

end Holant.Pauli.Projective

namespace Holant.Pauli.Sites.Selection.Plan.Viewed.Book
open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Physical (Input)
open Oracle.Chart.Weyl
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {f : Input ℂ D I} {v : V}
  (a : Occupied W f v) (T : Block (A:=A) (F:=F) (f:=f) v a.val)
  (J : W.Registering) (H : Holant.Pauli.Physical S) (avail : ∀ v, Available (N.P v) S (f v))

def retainedProjector (i : W.retainedAt f v a.val) (j : Fin (siteBasis J H avail v a.val i).n) :=
  (siteBasis J H avail v a.val i).T.changed
    (rowFrame F v a.val i.val).val (rowFrame F v a.val i.val).valᴴ j

theorem retained_product_test {s : Slice (W.Row v a.val) (W.retainedAt f v a.val) → ℂ}
    (hs : ∃ c : ℂ, c ≠ 0 ∧ s = c • residualRow a T) :
    ∃ g, ProductTest (retainedProjector (F:=F) a J H avail) s g ∧ g ⬝ᵥ s = 1 := by
  let _ : ∀ i : W.retainedAt f v a.val, AddCommGroup (Fin (siteBasis J H avail v a.val i).n) :=
    fun i => (siteBasis J H avail v a.val i).group
  let R := W.compatibleSet f v a.val T.ready
  obtain ⟨c,hc,rfl⟩ := hs
  have hs := least_test J H avail v a.val T.Q T.nz
  have hn := R.norm T.Q T.nz
  obtain ⟨ht,hg⟩ := Projective.changed_product_test
    (fun i : W.retainedAt f v a.val => (siteBasis J H avail v a.val i).T)
    hs hn (fun i => rot_right (rowFrame F v a.val i.val))
    (fun i => rot_left (rowFrame F v a.val i.val))
  let g := (R.mass T.Q • star (R.registered T.Q T.z)) ᵥ*
    Oracle.Chart.Weyl.kron (fun i : W.retainedAt f v a.val => (rowFrame F v a.val i.val).valᴴ)
  have hrow : Oracle.Chart.Weyl.kron (fun i : W.retainedAt f v a.val =>
      (rowFrame F v a.val i.val).val) *ᵥ R.registered T.Q T.z = residualRow a T := rfl
  refine ⟨c⁻¹ • g,?_,?_⟩
  · intro M hM
    have he := (ht M hM).renormalize (inv_ne_zero hc)
    rw [inv_inv,hrow] at he
    exact he
  · change (c⁻¹ • g) ⬝ᵥ (c • residualRow a T) = 1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    rwa [hrow] at hg

end Holant.Pauli.Sites.Selection.Plan.Viewed.Book
