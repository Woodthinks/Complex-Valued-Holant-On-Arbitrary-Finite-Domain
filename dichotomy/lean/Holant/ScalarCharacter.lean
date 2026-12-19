import Holant.ScalarFrame
import Holant.ChannelFlagOrderExtension

/-! Multiplicative relations between possible readings of a classical
sector are sufficient for a real-valued character to give a tangent.
The two applications are the archimedean size and the valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Display
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation
open scoped MatrixOrder ComplexOrder Classical
variable {X K I : Type} [Fintype X] [Fintype K] [DecidableEq K] [Fintype I]
    {U : Matrix X K ℂ} {E : I → Op X}

structure Character where
  val : ℂ → ℝ
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y

namespace Character
instance : CoeFun Character fun _ => ℂ → ℝ := ⟨val⟩

variable (L : Character)

theorem one : L 1 = 0 := by
  have h := L.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem pow {x : ℂ} (hx : x ≠ 0) (n : ℕ) : L (x^n) = (n:ℝ) * L x := by
  induction n with
  | zero => simp [L.one]
  | succ n ih =>
    rw [pow_succ,L.mul (pow_ne_zero n hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem prod {J : Type} {f : J → ℂ} (h : ∀ i, f i ≠ 0) (s : Finset J) :
    L (∏ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction with
  | empty => simp [L.one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,L.mul (h i) (prod_ne_zero_iff.mpr fun j _ => h j),ih]

def size : Character :=
  ⟨fun z => Real.log ‖z‖,fun hx hy => by rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr hy)]⟩

def order {k : Type} [Field k] (v : Descent.Place k) {p : ℕ} [CharP k p] (hp : p.Prime) : Character :=
  ⟨fun z => (v.totalOrd hp z : ℝ),fun hx hy => by rw [v.totalOrd_mul hp hx hy,Rat.cast_add]⟩

theorem tangent (h : Sectors E) (hu : Uᴴ * U = 1) (hs : ∑ i, E i = U * Uᴴ)
    {R : Set (Op K)} (h1 : 1 ∈ R) (hm : ∀ A ∈ R, ∀ B ∈ R, A * B ∈ R)
    {f : I → ℂ} (h0 : ∀ i, f i ≠ 0) (hf : expand Uᴴ (diag E f) ∈ R) :
    expand Uᴴ (diag E (fun i => (L (f i) : ℂ))) ∈ Mixing.tangent R := by
  obtain ⟨V,l,hv⟩ := frame h hu hs
  rw [hv] at hf ⊢
  apply tangent_from_diagonal h1 hm (p := f ∘ l) (subset_cone _ ⟨_,hf,rfl⟩)
  intro n x y e
  have a := L.prod (fun i => h0 (l (x i))) univ
  have b := L.prod (fun i => h0 (l (y i))) univ
  simp only [Function.comp_apply] at e ⊢
  rw [e,b] at a
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,a]

end Character
end Holant.Pauli.Display
