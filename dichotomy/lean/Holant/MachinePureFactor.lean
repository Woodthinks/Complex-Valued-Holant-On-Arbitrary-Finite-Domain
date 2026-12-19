import Holant.MachinePurePositions
import Holant.MachinePureProduct

/-!
# Simultaneous pure-pair extraction with phase

All pair matrices are the actual invertible matrices supplied by
the rank-one cuts. The residual tensor is obtained by fixing all
paired positions at one common nonzero entry and dividing by the
product of the corresponding pair entries.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready

open Bundle Oracle
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} (h : Ready f)

omit [∀ i, DecidableEq (D i)] in
theorem free_unpaired {i : I} (hi : h.Free i) (hd : 1 < h.ranks.dim i) :
    ∀ j, j ≠ i → h.ranks.rank {j,i} ≠ 1 :=
  fun j ne r => hi j ⟨hd,ne,r⟩

def factors (p : h.Pairs) : Paired f p.val.1 p.val.2 :=
  Classical.choice p.property.1.extract

abbrev Family := ∀ p : h.Pairs, Paired f p.val.1 p.val.2
variable (Q : h.Family)

def val (p : h.Pairs) (z : h.Joint p) := (Q p).W z.1 z.2

theorem cut : CutProduct.Separate (fun x y => f (h.joined x y)) (h.val Q) := by
  intro p x y z he
  dsimp only
  rw [(Q p).value (h.joined x y),(Q p).value (h.joined x z),h.outside x he,
    joined_first,joined_last,joined_first,joined_last,val,val]
  ac_rfl

include h in
omit [∀ i, DecidableEq (D i)] in
theorem anchor : ∃ x, f x ≠ 0 := by
  obtain ⟨x,_,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ x, f x * star (f x)) ≠ 0 from h.normalized.trans_ne one_ne_zero)
  exact ⟨x,left_ne_zero_of_mul t⟩

def residual (z : Config D) (x : Config h.Loose) :=
  f (h.joined x (h.wired z)) / ∏ p, h.val Q p (h.wired z p)

variable {z : Config D}

theorem live (hz : f z ≠ 0) (p : h.Pairs) : h.val Q p (h.wired z p) ≠ 0 := by
  rw [(Q p).value z] at hz
  exact left_ne_zero_of_mul hz

theorem factorization (hz : f z ≠ 0) (a : Config D) :
    f a = h.residual Q z (h.alone a) * ∏ p, (Q p).W (a p.val.1) (a p.val.2) := by
  have e := CutProduct.split (h.cut Q) (h.wired z) (h.live Q hz) (h.alone a) (h.wired a)
  rw [h.restore] at e
  exact e

theorem residual_live (hz : f z ≠ 0) : h.residual Q z (h.alone z) ≠ 0 :=
  left_ne_zero_of_mul ((h.factorization Q hz z).symm.trans_ne hz)

theorem simultaneous :
    ∃ (g : Config h.Loose → ℂ), g ≠ 0 ∧
      ∀ a, f a = g (h.alone a) * ∏ p, (Q p).W (a p.val.1) (a p.val.2) := by
  obtain ⟨z,hz⟩ := h.anchor
  exact ⟨h.residual Q z,fun zg => h.residual_live Q hz (congrFun zg _),h.factorization Q hz⟩

end Holant.Pauli.Change.Ready
