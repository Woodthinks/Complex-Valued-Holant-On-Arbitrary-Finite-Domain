import Holant.ListedLive
import Holant.ListRing

/-! Evaluation when each reduced vertex table has at most one nonzero row.
Closedness forces the surviving rows to agree on both ends of every edge. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
open Oracle Oracle.Book
open scoped Classical

namespace Packed

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {f : Tensor K C D}

private theorem diagonal_of_unique_support (hc : Closed f) {a : Word C D} (ha : f a ≠ 0)
    (hs : ∀ b, f b ≠ 0 → b = a) : ∃ x, diagonal x = a := by
  refine ⟨fun c => a (c, false), ?_⟩
  funext i
  rcases i with ⟨c, _ | _⟩
  · rfl
  by_contra h
  let w : C → D → ℝ := fun j d => if j = c ∧ d = a (c, true) then 1 else 0
  have hw : weight w a = -1 := by
    rw [weight, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, signed, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · simp [w, diagonal] at h ⊢
      simp [h]
    · intro j _ hj
      simp [w, hj]
  have hh := hc 1 w (by
    rw [act_one]
    intro b hb
    rw [hs b hb, hw]
    norm_num)
  obtain ⟨g, hg⟩ := hh
  have hz : grade (act 1 f) w = 0 := by
    rw [act_one]
    funext b
    by_cases hb : f b = 0
    · simp [grade, hb]
    · rw [hs b hb]
      simp [grade, hw]
  exact act_ne g (fun e => ha (congrFun e a)) (hg.trans hz)

end Packed

namespace Data

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- Each local table is supported on at most one assignment of its ports. -/
def PointSupport (d : Data D) : Prop :=
  ∀ v t u, d.table v t ≠ 0 → d.table v u ≠ 0 → t = u

omit [Nonempty D] in
theorem value_of_pointSupport (d : Data D) [DecidableEq d.C]
    (hc : Packed.Closed (Physical.pack d.pin d.table)) (hs : d.PointSupport) :
    d.value = ∏ v, ∑ t, d.table v t := by
  by_cases hl : d.live
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hl
    have support (b : Packed.Word d.C D) (hb : Physical.pack d.pin d.table b ≠ 0) : b = a := by
      apply (Physical.layout d.pin D).injective
      funext v
      exact hs v _ _ (Finset.prod_ne_zero_iff.mp hb v (Finset.mem_univ v))
        (Finset.prod_ne_zero_iff.mp ha v (Finset.mem_univ v))
    obtain ⟨x, hx⟩ := Packed.diagonal_of_unique_support hc ha support
    unfold value Packed.contract
    trans Physical.pack d.pin d.table (Packed.diagonal x)
    · refine Finset.sum_eq_single_of_mem x ?_ ?_
      · simp
      intro y _ hy
      by_contra hn
      have he := (support (Packed.diagonal y) hn).trans hx.symm
      exact hy (funext fun c => congrFun he (c, false))
    · rw [hx, Physical.pack]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hv := Finset.prod_ne_zero_iff.mp ha v (Finset.mem_univ v)
      symm
      exact Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun t _ ht =>
        by_contra fun hn => ht (hs v _ _ hn hv))
  · rw [d.dead hl]
    obtain ⟨v, hv⟩ := not_forall.mp (mt d.live_iff.mpr hl)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    exact Finset.sum_eq_zero fun t _ => by simpa using not_exists.mp hv t

variable {X : Type} {enc : X → Word} {S : X → Data D}

omit [DecidableEq D] [Nonempty D] in
theorem InputData.pointSupport (h : InputData enc S) : Tests enc (fun x => (S x).PointSupport) := by
  unfold PointSupport
  apply Book.all h.nodes
  intro Y code r v hr hv
  have hr' := h.again r hr
  apply Book.all (hr'.labels_list hv)
  intro Z c s t hs ht
  have hrs := hr.read s hs
  have hvs := hv.read s hs
  apply Book.all ((h.again (r ∘ s) hrs).labels_list hvs)
  intro U source q u hq hu
  have read := hrs.read q hq
  have node := hvs.read q hq
  have row := ht.read q hq
  have a := h.entries (r ∘ s ∘ q) _ _ read node row
  have b := h.entries (r ∘ s ∘ q) _ _ read node hu
  have zero := h.ops.zero.read (r ∘ s ∘ q) read
  exact (((a.eq zero).or (b.eq zero)).or (Book.eq row hu)).iff (fun _ => by tauto)

omit [Nonempty D] in
theorem InputData.pointSupport_value (h : InputData enc S) [∀ x, DecidableEq (S x).C]
    (hc : ∀ x, Packed.Closed (Physical.pack (S x).pin (S x).table))
    (hs : ∀ x, (S x).PointSupport) : (order S).Val enc (fun x => (S x).value) := by
  apply (h.ops.timesAll (f := fun x v => ∑ t, (S x).table v t) h.nodes ?_).cong
    (fun x => ((S x).value_of_pointSupport (hc x) (hs x)).symm)
  intro Y code r v hr hv
  have d := h.again r hr
  apply d.ops.total (f := fun y t => (S (r y)).table (v y) t) (d.labels_list hv)
  intro Z source q t hq ht
  exact d.entries q (fun z => v (q z)) t hq (hv.read q hq) ht

end Data
end Holant.Channel.Filtration
