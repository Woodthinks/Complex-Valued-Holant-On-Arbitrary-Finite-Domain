import Framework.Ambiguity
import Framework.SmallWords

/-! In characteristic two every Weyl letter is its own mate. The charge
monoid then has an exact model as a binary linear code. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
noncomputable section
namespace Holant.Framework.Weyl
open Charge BinaryCode Structure
variable {D : Type} [Field D] [CharP D 2] [Fintype D] [DecidableEq D]
variable (ψ : AddChar D ℂ) (F : Alphabet D)

def parityCode : Code (D × D) :=
  Submodule.span K {v | ∃ (i : Fin F.count) (x : Fin (F.arity i) → D × D),
    ambiguity ψ (F.entry i) x ≠ 0 ∧ (total mate x).2=v}

omit [Fintype D] [DecidableEq D] in
theorem fixed (i : D × D) : mate i=i := by simp [mate,CharTwo.neg_eq]

omit [Fintype D] in
theorem zeroth {B : Type} [Fintype B] (x : B → D × D) : (total mate x).1=0 := by
  funext i
  rw [signed mate (fun a => by simp [mate]),fixed,sub_self];rfl

theorem translation (u : Charge.Group (D × D)) :
    u ∈ computed ψ F ↔ u.1=0 ∧ u.2 ∈ parityCode ψ F := by
  constructor
  · intro m
    induction m using AddSubmonoid.closure_induction with
    | zero => exact ⟨rfl,Submodule.zero_mem _⟩
    | add _ _ _ _ a b =>
      exact ⟨by rw [Prod.fst_add,a.1,b.1,add_zero],Submodule.add_mem _ a.2 b.2⟩
    | mem _ m =>
      obtain ⟨i,x,t,rfl⟩ := m
      exact ⟨zeroth x,Submodule.subset_span ⟨_,_,t,rfl⟩⟩
  rintro ⟨z,k⟩
  rw [show u=(0,u.2) from Prod.ext z rfl]
  generalize u.2=v at k ⊢
  induction k using Submodule.span_induction with
  | zero => exact AddSubmonoid.zero_mem _
  | add a b _ _ i j => simpa only [Prod.mk_add_mk,zero_add] using (computed ψ F).add_mem i j
  | smul a b _ i =>
    rcases bit a with rfl|rfl
    · rw [zero_smul];exact AddSubmonoid.zero_mem _
    rw [one_smul];exact i
  | mem _ m =>
    obtain ⟨i,x,t,rfl⟩ := m
    rw [← zeroth x]
    exact AddSubmonoid.subset_closure ⟨_,_,t,rfl⟩

omit [Fintype D] in
theorem two_letters {s t : D × D} (e : s ≠ t) :
    letter mate s - letter mate t=((0,bits {s,t}) : Charge.Group (D × D)) := by
  apply Prod.ext
  · funext i
    simp [letter,fixed]
  funext i
  by_cases p : i=s
  · subst i; simp [letter,bits_val,e,e.symm,fixed]
  by_cases q : i=t
  · subst i; simp [letter,bits_val,e,fixed,CharTwo.neg_eq]
  simp [letter,bits_val,p,q,Ne.symm p,Ne.symm q,fixed]

theorem code_test {ψ : AddChar D ℂ} (h : ψ.IsPrimitive)
    (p : (system h).Supplied (bend (F := F))) :
    (∀ M ∈ ordinary F, ∃ (i : D × D) (c : ℂ), M=c • W ψ i.1 i.2) ↔
      ∀ s t : D × D, s ≠ t → bits {s,t} ∉ parityCode ψ F := by
  rw [exact_test h F p]
  refine forall_congr' fun s => forall_congr' fun t => ?_
  by_cases e : s=t
  · simp [e]
  rw [two_letters e,translation]
  simp

end Holant.Framework.Weyl
