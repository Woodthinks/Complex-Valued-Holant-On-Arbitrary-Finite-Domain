import Holant.ScalarEmpiricalResidue
import Holant.PackedBlockSum

/-! Numerical sector names may omit inactive coordinates. Their fibre
sums agree with the exact displayed scalar on every retained label. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Channel.Filtration.Packed
open scoped Classical

variable {C D W K : Type} [Fintype C] [Fintype D] [Fintype W] [Field K]
  {I : W → Type} {pin : (Σ v,I v) ≃ C × Bool}

theorem fibreValue_labelled (label : C → D → D) (a : C → D) (f : Physical.Input K D I) :
    fibreValue label (Physical.pack pin f) a =
      Many.Local.labelledSum pin (fun _ => D) (fun c j x => label c x = j) a f := by
  let p (x : C → D) := ∏ v,f v (Many.Local.layout pin (x,x) v)
  have h (x : C → D) : Physical.pack pin f (diagonal x) = p x := by
    unfold Physical.pack p
    refine Finset.prod_congr rfl fun v _ => congrArg (f v) (funext fun i => ?_)
    simp only [Physical.layout,diagonal,Many.Local.layout,Equiv.coe_fn_mk,ite_self]
  calc
    fibreValue label (Physical.pack pin f) a = ∑ x : {x : C → D // labelRow label x = a}, p x.val := by
      simp only [fibreValue,h]
      exact (fibreRows label a).sum_comp (fun x => p x.val)
    _ = _ := by
      unfold Many.Local.labelledSum
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun x => by simp only [Finset.mem_filter,Finset.mem_univ,
        true_and,labelRow,funext_iff]) p).symm

theorem named_fibre {J : C → Type} (M : ∀ c,J c → D → Prop) (name : ∀ c,J c ↪ D)
    (label : C → D → D) (f : Physical.Input K D I)
    (h : ∀ x : C → D, (∏ v,f v (Many.Local.layout pin (x,x) v)) ≠ 0 →
      ∀ c, ∃ j, M c j (x c) ∧ label c (x c) = name c j)
    (unique : ∀ c x j j',M c j x → M c j' x → j = j') (a : ∀ c,J c) :
    fibreValue label (Physical.pack pin f) (fun c => name c (a c)) =
      Many.Local.labelledSum pin J M a f := by
  rw [fibreValue_labelled]
  unfold Many.Local.labelledSum
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hval : (∏ v,f v (Many.Local.layout pin (x,x) v)) = 0
  · simp [hval]
  have he (c : C) : label c (x c) = name c (a c) ↔ M c (a c) (x c) := by
    obtain ⟨b,hb,hl⟩ := h x hval c
    rw [hl,(name c).injective.eq_iff]
    exact ⟨fun e => e ▸ hb,fun ha => unique c _ _ _ hb ha⟩
  simp only [he]

theorem fibre_outside_names {J : C → Type} (name : ∀ c,J c ↪ D)
    (label : C → D → D) (f : Physical.Input K D I)
    (h : ∀ x : C → D, (∏ v,f v (Many.Local.layout pin (x,x) v)) ≠ 0 →
      ∀ c, ∃ j,label c (x c) = name c j)
    (a : C → D) (ha : a ∉ Set.range (fun j : ∀ c,J c => fun c => name c (j c))) :
    fibreValue label (Physical.pack pin f) a = 0 := by
  rw [fibreValue_labelled]
  unfold Many.Local.labelledSum
  refine Finset.sum_eq_zero fun x _ => ?_
  split
  · rename_i hx
    by_contra hval
    choose j hj using h x hval
    exact ha ⟨j,funext fun c => (hj c).symm.trans (hx c)⟩
  · rfl

end Holant.Channel.Filtration.Packed
