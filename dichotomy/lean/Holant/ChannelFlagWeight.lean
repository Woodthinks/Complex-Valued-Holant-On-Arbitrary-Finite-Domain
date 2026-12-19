import Holant.ChannelFlagCell

/-!
# From physical weights to flags, and back

An admissible filtration on the blocks defines edge weights in any
adapted basis. Conversely every admissible choice of weights on the
physical states gives such a filtration after a common positive scaling.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


def degree (w : C → D → ℝ) (v : W) (r : I v → D) : ℝ :=
  ∑ i, signed (dual pin v i) (w (edge pin v i) (r i))

def Safe (f : Input K D I) (w : C → D → ℝ) : Prop :=
  ∀ v r, f v r ≠ 0 → degree pin w v r ≤ 0

def Fixed (f : Input K D I) (w : C → D → ℝ) : Prop :=
  ∀ v r, f v r ≠ 0 → degree pin w v r = 0

omit [Fintype D] [DecidableEq D] [∀ v, DecidableEq (I v)] in
theorem degree_scale (w : C → D → ℝ) (a : ℝ) (v : W) (r : I v → D) :
    degree pin (fun c d => a * w c d) v r = a * degree pin w v r := by
  unfold degree
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases dual pin v i <;> simp [signed]

omit [DecidableEq D] in
theorem shrink [Fintype C] (w : C → D → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ c, Box (fun i => a * w c i) := by
  let u := 1 + ∑ i : C × D, |w i.1 i.2|
  have hu : 0 < u := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨u⁻¹, inv_pos.mpr hu, fun c d => abs_le.mp ?_⟩
  rw [abs_mul,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu,mul_one]
  exact (single_le_sum (f := fun i : C × D => |w i.1 i.2|)
    (fun _ _ => abs_nonneg _) (mem_univ (c,d))).trans (le_add_of_nonneg_left zero_le_one)

variable (f : Input K D I) (y : Tuple K (Family K p)) (b : Frames K (Family K p))

def read (c : C) (i : D) : ℝ :=
  let n := number K (p c) i
  (y (c,n.1)).ht (b (c,n.1) n.2)

theorem read_coord (c : C) (a : D) (i : Slot K (p c) a) :
    read p y b c (coord K (p c) a i) = (y (c,a)).ht (b (c,a) i) := by
  exact congrArg (fun n : Σ a : D, Slot K (p c) a => (y (c,n.1)).ht (b (c,n.1) n.2))
    ((number K (p c)).apply_symm_apply ⟨a,i⟩)

theorem degree_eq (v : W) (t : I v → D) (r : Cell K pin p v t) :
    degree pin (read p y b) v (word K pin p v t r) =
      Table.weight ((patch pin p f v).pick t) (dual pin v)
        (fun j => y (home pin v j)) (localFrame pin p f b v) r := by
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (signed _) (read_coord p y b (edge pin v i) (t i) (r i))

theorem safe_iff (h : Fits y b) :
    Program.admissible (patch pin p f) y ↔ Safe pin (Many.Local.act pin (gauge p b) f) (read p y b) := by
  have hf (v : W) : Fits (fun j => y (home pin v j)) (localFrame pin p f b v) :=
    fun _ => h _
  constructor
  · intro h₀ v r hr
    obtain ⟨t,s,rfl⟩ := word_surjective K pin p v r
    rw [degree_eq pin p f]
    exact (Table.feasible_iff (hf v)).mp (h₀ v _) _
      ((enabled pin p f b v _ _).mpr hr)
  · intro hs v t
    refine (Table.feasible_iff (hf v)).mpr fun r hr => ?_
    exact (degree_eq pin p f y b v t r).symm.trans_le
      (hs _ _ ((enabled pin p f b v _ _).mp hr))

theorem induce {w : C → D → ℝ} (hw : ∀ c, Box (w c)) :
    ∃ x, Fits x b ∧ read p x b = w := by
  let f := fun a : C × D => fun i : Slot K (p a.1) a.2 => w a.1 (coord K (p a.1) a.2 i)
  have hb : ∀ a, Box (f a) := fun a _ => hw a.1 _
  let x : Tuple K (Family K p) := fun a => frame (b a) (f a) (hb a)
  refine ⟨x, fun a => frame_adapted _ _ _,?_⟩
  funext c d
  obtain ⟨j,hj⟩ := cover K (p c) d
  exact (congrArg (read p x b c) hj.symm).trans
    ((read_coord p x b c _ j).trans ((frame_at _ _ _ _).trans (congrArg (w c) hj)))


end Physical

end Holant.Channel.Filtration