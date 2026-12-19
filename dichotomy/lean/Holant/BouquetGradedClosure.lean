import Holant.ChannelFlagQR
import Holant.ChannelFlagFiltered
import Holant.Dilation

/-! Balance rules out a proper initial degeneration after any invertible
change of frame. The weighted triangular correction makes that change of
frame unitary without changing the initial form up to an invertible map. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet

open Gauge Matrix
open Channel.Filtration
open Channel.Filtration.Packed hiding act
open Channel.Filtration.Triangular
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem weight_eq (w : Weights D) (x : Port → D) : weight w x = exponent w x := by
  simp [weight,exponent,Fintype.sum_prod_type,signed,sub_eq_add_neg,add_comm]

omit [DecidableEq D] in
private theorem fixed_of_balanced {T : Four D} (hb : Directed.Balanced T)
    {w : Weights D} (hs : Safe T w) : Fixed T w := by
  have hzero : ∑ x, weight w x * Complex.normSq (T x) = 0 := by
    simpa only [weight_eq] using mean_zero T hb w
  have hneg (x : Port → D) : weight w x * Complex.normSq (T x) ≤ 0 := by
    by_cases e : T x = 0
    · simp [e]
    · exact mul_nonpos_of_nonpos_of_nonneg (hs x e) (Complex.normSq_nonneg _)
  intro x hx
  have hx' := (Finset.sum_eq_zero_iff_of_nonpos fun x _ => hneg x).mp hzero x (Finset.mem_univ x)
  exact (mul_eq_zero.mp hx').resolve_right (Complex.normSq_pos.mpr hx).ne'

private theorem act_unitary_eq_rotate (g : Channel.Filtration.Physical.Group ℂ Bool D)
    (h : ∀ c, dot (g c) = 1) (T : Four D) :
    Packed.act g T = rotate (fun c => ⟨(g c).val, Matrix.mem_unitaryGroup_iff.mpr (h c)⟩) T := by
  have hi (c : Bool) : (g c).inv = (g c).valᴴ := by
    calc
      (g c).inv = (g c).inv * (1 : Matrix D D ℂ) := (Matrix.mul_one _).symm
      _ = _ := by rw [← h c,dot,← mul_assoc,(g c).inv_val,one_mul]
  funext x
  unfold Packed.act rotate Gauge.act
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rcases a with ⟨c,_|_⟩
  · rfl
  · change (g c).inv (y (c,true)) (x (c,true)) = star ((g c).val (x (c,true)) (y (c,true)))
    rw [hi,Matrix.conjTranspose_apply]

/-- A balanced bouquet is closed under algebraic initial degenerations. -/
theorem graded_closed_of_balanced [Nonempty D] {T : Four D} (hb : Directed.Balanced T) : Closed T := by
  intro g w hs
  choose a ha hfilter hunit using fun c => Triangular.qr (fun _ => Classical.arbitrary D)
    (w c) (g c) (by
      unfold Fiber.Preserves Fiber.Stays
      exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
  have hf : Filtered w w a := hfilter
  have hsafe : Safe (Packed.act (a * g) T) w := by
    rw [Packed.act_mul]
    exact hf.safe hs
  have hfixed : Fixed (Packed.act (a * g) T) w := by
    rw [act_unitary_eq_rotate (a*g) hunit] at hsafe ⊢
    exact fixed_of_balanced (rotate_balanced hb _) hsafe
  have hx : Packed.act g T = Packed.act a⁻¹ (Packed.act (a*g) T) := by
    rw [← Packed.act_mul,← mul_assoc,inv_mul_cancel,one_mul]
  have hg : grade (Packed.act g T) w = Packed.act hf.inv.core (Packed.act (a*g) T) := by
    rw [hx,hf.inv.initial hsafe,hfixed.grade_eq]
  exact ⟨hf.inv.core * (a*g),by rw [Packed.act_mul, hg]⟩

end Holant.Bouquet
