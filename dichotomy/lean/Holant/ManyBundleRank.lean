import Holant.ManyBundleMarginal
import Holant.ChannelMatchedRank
import Holant.ChannelRankContinuity

/-! Rank persistence on a physical bundle follows by adjoining the physical
wires one at a time. The states are normalized only inside the matched join
argument, so their original convergence and available diagrams are unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Channel Pauli Pauli.Change Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem rank_scalar {J : Type} [Fintype J] (M : Channel.Op J) {a : ℂ} (h : a ≠ 0) :
    (a • M).rank = M.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero h)

/-- Positive tests on a convergent matrix family preserve the joint rank when
the two marginal ranks persist and the limiting state has nonzero trace. -/
theorem joint_rank_of_reader [DecidableEq X] [Nonempty X] [DecidableEq Y] [Nonempty Y]
    {A : ℕ → Channel.Op (X × Y)} {B : Channel.Op (X × Y)}
    (ha : Tendsto A atTop (𝓝 B)) (hb : trace B ≠ 0) (hp : ∀ n, (A n).PosSemidef)
    (hm : ∀ᶠ n in atTop, Reader.Pass (A n))
    (hl : ∀ᶠ n in atTop, (left (A n)).rank = (left B).rank)
    (hr : ∀ᶠ n in atTop, (right (A n)).rank = (right B).rank) :
    ∀ᶠ n in atTop, (A n).rank = B.rank := by
  let H := fun M : Channel.Op (X × Y) => (trace M)⁻¹ • M
  have ht : Tendsto (fun n => trace (A n)) atTop (𝓝 (trace B)) :=
    ((show Continuous (trace : Channel.Op (X × Y) → ℂ) from
      continuous_finsetSum _ fun x _ => continuous_id.matrix_elem x x).tendsto B).comp ha
  have hne := ht.eventually_ne hb
  have hlim : Tendsto (H ∘ A) atTop (𝓝 (H B)) := (ht.inv₀ hb).smul ha
  have hmatch : ∀ᶠ n in atTop, Matched (H (A n)) := by
    filter_upwards [hm,hne] with n hn hnz
    have hA : A n ≠ 0 := by
      intro hz
      exact hnz (by simp [hz])
    obtain ⟨c,_,M,he⟩ := hn (hp n) hA
    have ht' : c * trace (A n) = 1 := by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← he, Blocks.rho_trace]
    have hc : c = (trace (A n))⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hnz).mpr ht'
    exact ⟨M,by change M.rho = (trace (A n))⁻¹ • A n; rw [← hc,← he]⟩
  have hL : ∀ᶠ n in atTop, (left (H (A n))).rank = (left (H B)).rank := by
    filter_upwards [hne,hl] with n hn h
    simpa only [H,left_smul,rank_scalar _ (inv_ne_zero hn),rank_scalar _ (inv_ne_zero hb)] using h
  have hR : ∀ᶠ n in atTop, (right (H (A n))).rank = (right (H B)).rank := by
    filter_upwards [hne,hr] with n hn h
    simpa only [H,right_smul,rank_scalar _ (inv_ne_zero hn),rank_scalar _ (inv_ne_zero hb)] using h
  have hP (n : ℕ) : (H (A n)).PosSemidef := (hp n).smul (inv_nonneg.mpr (hp n).trace_nonneg)
  have hj := joint_rank_of_matched hlim hP hmatch hL hR
  filter_upwards [hne,hj] with n hn h
  simpa only [H,Function.comp_apply,rank_scalar _ (inv_ne_zero hn),rank_scalar _ (inv_ne_zero hb)] using h

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]

omit [DecidableEq D] in
theorem reduced_trace_eq {s : Finset I} (f : (I → D) → ℂ)
    (Q : Change.Bundle (fun _ : I => D) s X) :
    trace (reduced f Q) = ∑ a, f a * star (f a) := by
  let B := Change.Bundle.view (fun _ : I => D) sᶜ
  have hs := Fintype.sum_equiv (Q.split B rfl).symm
    (fun p => f ((Q.split B rfl).symm p) * star (f ((Q.split B rfl).symm p)))
    (fun a => f a * star (f a)) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at hs
  simpa only [trace,Matrix.diag_apply,reduced_entry f Q B rfl] using hs

omit [Fintype X] [DecidableEq D] in
theorem continuous_reduced {s : Finset I} (Q : Change.Bundle (fun _ : I => D) s X) :
    Continuous (fun f : (I → D) → ℂ => reduced f Q) := by
  apply continuous_matrix
  intro a b
  simp only [reduced,unfoldAt,Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply]
  exact continuous_finsetSum _ fun _ _ => (continuous_apply _).mul ((continuous_apply _).star)

omit [Fintype X] [DecidableEq D] in
/-- A positive-order domination between two reduced states survives tracing
out every wire except a chosen physical position. -/
theorem reduced_one_le {s : Finset I} (Q : Change.Bundle (fun _ : I => D) s X)
    {i : I} (hi : i ∈ s) {f g : (I → D) → ℂ} {a : ℂ}
    (h : reduced f Q ≤ a • reduced g Q) :
    reduced f (Change.Bundle.one (fun _ : I => D) i) ≤
      a • reduced g (Change.Bundle.one (fun _ : I => D) i) := by
  let U := Change.Bundle.one (fun _ : I => D) i
  let V := Change.Bundle.view (fun _ : I => D) (s.erase i)
  have hd : Disjoint {i} (s.erase i) := by simp
  have hu : s = {i} ∪ s.erase i := by rw [Finset.singleton_union, Finset.insert_erase hi]
  let W := U.pair V hd hu
  have hw : reduced f W ≤ a • reduced g W := by
    rw [reduced_submatrix f W Q, reduced_submatrix g W Q]
    exact sub_nonneg.mp ((sub_nonneg.mpr h).posSemidef.submatrix (W.equiv Q)).nonneg
  have hx := (left_pos (sub_nonneg.mpr hw).posSemidef).nonneg
  rw [Mixing.left_sub, left_smul, reduced_left f U V hd hu, reduced_left g U V hd hu] at hx
  exact sub_nonneg.mp hx

omit [DecidableEq D] in
theorem reduced_rank_eventually_of_domination [DecidableEq X]
    {s : Finset I} (Q : Change.Bundle (fun _ : I => D) s X)
    {f : ℕ → (I → D) → ℂ} {g : (I → D) → ℂ} (ht : Tendsto f atTop (𝓝 g))
    (hd : ∀ᶠ n in atTop, ∃ a : ℂ, reduced (f n) Q ≤ a • reduced g Q) :
    ∀ᶠ n in atTop, (reduced (f n) Q).rank = (reduced g Q).rank := by
  filter_upwards [rank_eventually_ge (((continuous_reduced Q).tendsto g).comp ht),hd] with n hn h
  obtain ⟨a,ha⟩ := h
  apply le_antisymm _ hn
  have hle := rank_mono_psd (reduced_psd (f n) Q) ha
  by_cases hz : a = 0
  · rw [hz,zero_smul,Matrix.rank_zero] at hle
    exact hle.trans (Nat.zero_le _)
  · rwa [rank_scalar _ hz] at hle

variable {C : Type} [Fintype C] [DecidableEq C]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (p : I → C × Bool)

/-- The rank on a physical bundle persists when its single physical wires
have stable rank and each such wire passes the positive test against any
other bundle. -/
theorem available_bundle_rank {f : ℕ → (I → D) → ℂ} {g : (I → D) → ℂ}
    (ht : Tendsto f atTop (𝓝 g)) (hg : ∑ a, g a * star (g a) ≠ 0)
    (hf : ∀ᶠ n in atTop, Assembly.Available (fun i => spot D (p i)) S (f n))
    (hspot : ∀ (i : I) {Y : Type} [Fintype Y] (Q : Placement C D Y)
      {R : Channel.Op (D × Y)}, ((spot D (p i)).pair Q).Allows S R → Reader.Pass R)
    (s : Finset I)
    (hsite : ∀ i ∈ s, ∀ᶠ n in atTop,
      (reduced (f n) (Change.Bundle.one (fun _ : I => D) i)).rank =
      (reduced g (Change.Bundle.one (fun _ : I => D) i)).rank) :
    ∀ᶠ n in atTop, (reduced (f n) (Change.Bundle.view (fun _ : I => D) s)).rank =
      (reduced g (Change.Bundle.view (fun _ : I => D) s)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let W := Change.Bundle.view (fun _ : I => D) ∅
    let : IsEmpty ((↑(∅ : Finset I)) : Type) := ⟨fun x => Finset.notMem_empty x.val x.property⟩
    let : Unique (Slice (fun _ : I => D) ∅) := Pi.uniqueOfIsEmpty _
    have ht' := ((continuous_reduced W).tendsto g).comp ht
    have hr : (reduced g W).rank = 1 := by
      have h : reduced g W default default ≠ 0 := by
        have he := reduced_trace_eq g W
        rw [Matrix.trace, Fintype.sum_unique] at he
        change reduced g W default default = _ at he
        rwa [he]
      rw [← Fintype.card_unique (α := Slice (fun _ : I => D) ∅)]
      apply Matrix.rank_of_det_ne_zero
      rwa [Matrix.det_unique]
    filter_upwards [rank_eventually_ge ht'] with n hn
    change (reduced (f n) W).rank = (reduced g W).rank
    exact le_antisymm ((Matrix.rank_le_card_width _).trans (by rw [Fintype.card_unique, hr])) hn
  | @insert i s hi ih =>
    let U := Change.Bundle.one (fun _ : I => D) i
    let V := Change.Bundle.view (fun _ : I => D) s
    let hd : Disjoint {i} s := by simpa using hi
    let hu : insert i s = {i} ∪ s := by simp
    let W := U.pair V hd hu
    let L := (Assembly.single (fun i => spot D (p i)) i).pair
      (Assembly.view (fun i => spot D (p i)) s) hd hu
    have hl : ∀ᶠ n in atTop, (left (reduced (f n) W)).rank = (left (reduced g W)).rank := by
      filter_upwards [hsite i (Finset.mem_insert_self _ _)] with n hn
      simpa only [W,reduced_left] using hn
    have hr : ∀ᶠ n in atTop, (right (reduced (f n) W)).rank = (right (reduced g W)).rank := by
      filter_upwards [ih (fun j hj => hsite j (Finset.mem_insert_of_mem hj))] with n hn
      simpa only [W,reduced_right] using hn
    have hs : ∀ᶠ n in atTop, Reader.Pass (reduced (f n) W) := hf.mono fun n hn =>
      hspot i _ (L.marginal hn)
    have hz : trace (reduced g W) ≠ 0 := by rwa [reduced_trace_eq]
    have ht' := ((continuous_reduced W).tendsto g).comp ht
    filter_upwards [joint_rank_of_reader ht' hz (fun n => reduced_psd (f n) W) hs hl hr] with n hn
    rwa [reduced_rank (f n) _ W, reduced_rank g _ W]

end Holant.Many
