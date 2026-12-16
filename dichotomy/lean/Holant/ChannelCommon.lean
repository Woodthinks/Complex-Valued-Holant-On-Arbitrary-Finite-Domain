import Holant.ChannelGram

/-!
# Fixing a common classical label

A query consists of the original network and a fixed list of auxiliary
closed networks sharing its classical index. The list of queries and their
coefficients depend only on the desired index and the family of allowed
closed networks. A class of indistinguishable indices is divided by its
cardinality. The argument works in the coefficient field itself.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Common

variable {R K I : Type} [Field R] (v : K → I → R)

/-- A product of closed networks keeping one label in common. -/
def test (w : List K) (i : I) : R := (w.map fun k => v k i).prod

def tests := Submodule.span R (Set.range (test v))

theorem unit_mem : (1 : I → R) ∈ tests v :=
  Submodule.subset_span ⟨[],rfl⟩

theorem extend {f : I → R} (hf : f ∈ tests v) (k : K) :
    v k * f ∈ tests v := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact Submodule.subset_span ⟨k::w,rfl⟩
  | zero => rw [mul_zero]; exact (tests v).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add]; exact (tests v).add_mem hx hy
  | smul c _ _ hx => rw [mul_smul_comm]; exact (tests v).smul_mem c hx

def Same (i j : I) := ∀ k, v k i = v k j

theorem same_eval {f : I → R} (hf : f ∈ tests v) {i j : I} (he : Same v i j) : f i = f j := by
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,rfl⟩ := hx
    have h : (fun k => v k i) = (fun k => v k j) := funext he
    rw [test,test,h]
  | zero => rfl
  | add _ _ _ _ hx hy => rw [Pi.add_apply,Pi.add_apply,hx,hy]
  | smul _ _ _ hx => rw [Pi.smul_apply,Pi.smul_apply,hx]

theorem select (i : I) (s : Finset I) : ∃ f ∈ tests v,
    f i = 1 ∧ ∀ j ∈ s, ¬Same v i j → f j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,unit_mem v,rfl,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨f,hf,hi,hs⟩ := ih
    by_cases h : Same v i j
    · refine ⟨f,hf,hi,fun t ht he => hs t ?_ he⟩
      exact (Finset.mem_insert.mp ht).resolve_left (fun e => he (e.symm ▸ h))
    unfold Same at h
    push Not at h
    obtain ⟨k,hk⟩ := h
    refine ⟨(v k i - v k j)⁻¹ • (v k * f - v k j • f),
      (tests v).smul_mem _ ((tests v).sub_mem (extend v hf k) ((tests v).smul_mem _ hf)),?_,?_⟩
    · simp [hi,sub_ne_zero.mpr hk]
    · intro t ht he
      rcases Finset.mem_insert.mp ht with rfl|ht
      · simp
      · simp [hs t ht he]

variable [Fintype I] [CharZero R]

/-- The coefficients work for all target networks simultaneously. -/
theorem fix_label (i : I) :
    ∃ (s : Finset (List K)) (c : List K → R), ∀ x : K,
      v x i = ∑ w ∈ s, c w * ∑ j, test v w j * v x j := by
  classical
  obtain ⟨f,hf,hi,hs⟩ := select v i Finset.univ
  let t := Finset.univ.filter (Same v i)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  have hp : (t.card : R) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ht).ne'
  have he (x : K) : ∑ j, f j * v x j = (t.card : R) * v x i := by
    calc
      _ = ∑ j ∈ t, f j * v x j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_
        have h : ¬Same v i j := fun he => hn (Finset.mem_filter.mpr ⟨hj,he⟩)
        rw [hs j hj h,zero_mul]
      _ = ∑ _j ∈ t, v x i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h := (Finset.mem_filter.mp hj).2
        rw [← same_eval v hf h,hi,one_mul,h x]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨c.support,fun w => (t.card : R)⁻¹ * c w,fun x => ?_⟩
  calc
    _ = (t.card : R)⁻¹ * ∑ j, f j * v x j := by rw [he,inv_mul_cancel_left₀ hp]
    _ = _ := by
      rw [← hc]
      simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm

end Holant.Channel.Common