import Holant.ClassicalFlowSum
import Holant.ClassicalFlowPair

/-!
# Tightness of monotone observables on the paired part
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical ComplexOrder MatrixOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}


def SameBranches (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) :=
  ∀ v a, W.ketAt N.ket v a ≠ 0 ↔ W.ketAt f v a ≠ 0

structure Potential (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ)
    (F : W.Point → ℂ) : Prop where
  off : ∀ x, W.hit f x → F x = 0
  along : ∀ x y M, W.Leap f x y M → F x ≤ F y

variable {f : ∀ v, Config (Local I B v) → ℂ} {F : W.Point → ℂ}
  {v : V} {a : W.LabelsAt v} {c : ℂ}
  [∀ p, DecidableEq (B p)]

omit [∀ p, DecidableEq (B p)] in
theorem Potential.through (hp : W.Potential f F) (h : Ready (c • W.ketAt f v a))
    (i j : W.Positions v) (e : h.Adjacent i j) :
    F (W.point v a i) ≤ F (W.peer (W.point v a j)) := by
  obtain ⟨M,hm⟩ := to_peer (W.point v a j)
  rcases e with ⟨hi,rfl⟩ | e
  · have hr : W.hit f (W.point v a i) :=
      (Oracle.Propagation.closed _ _).1 _ ⟨v,a,c,h,i,hi,rfl⟩
    rw [hp.off _ hr,hp.off _ ((hm.hit f).mp hr)]
  obtain ⟨Q⟩ := e.extract
  exact hp.along _ _ _ (.pair v a c h i j e Q hm)

theorem Potential.tight (hp : W.Potential f F) (hb : W.SameBranches f)
    (hf : W.CompleteAt f) (h : Ready (c • W.ketAt f v a)) :
    ∑ i, F (W.point v a i) = ∑ i, F (W.peer (W.point v a i)) := by
  let d := fun (w : V) (b : W.LabelsAt w) =>
    W.branchCharge w b * (∑ i, F (W.peer (W.point w b i))) -
      W.branchCharge w b * (∑ i, F (W.point w b i))
  have p (w : V) (b : W.LabelsAt w) : 0 ≤ d w b := by
    dsimp only [d]
    by_cases ha : W.ketAt N.ket w b = 0
    · rw [branch_zero _ _ ha,zero_mul,zero_mul,sub_zero]
    obtain ⟨u,_,g⟩ := hf w
    have hr := g b ((hb w b).mp ha)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (hr.pair_le _ _ (hp.through hr)) (branch_nonneg _ _))
  have hz : ∑ w, ∑ b, d w b = 0 := by
    simp only [d,Finset.sum_sub_distrib]
    rw [branch_stationary F,sub_self]
  have hv := (Finset.sum_eq_zero_iff_of_nonneg
    (fun w _ => Finset.sum_nonneg (fun b _ => p w b))).mp hz v (Finset.mem_univ _)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => p v b)).mp hv a (Finset.mem_univ _)
  have hu : W.ketAt N.ket v a ≠ 0 := (hb _ _).mpr (by
    intro he
    have g := h.normalized
    rw [he,smul_zero] at g
    simp [NormOne] at g)
  exact mul_left_cancel₀ (branch_pos v a hu).ne' (sub_eq_zero.mp ha).symm

theorem Potential.constant (hp : W.Potential f F) (hb : W.SameBranches f)
    (hf : W.CompleteAt f) {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (g : W.Leap f x y M) : F x = F y := by
  cases g with
  | pair v a c h i j e Q m =>
    have u := h.pair_tight _ _ (hp.through h) (hp.tight hb hf h) (.inr e)
    rwa [m.end_eq] at u

end Sites.Selection

end Holant.Pauli

