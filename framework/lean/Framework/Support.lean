import Framework.ChargeFlow

/-! Exact support on every finite boundary. A feasible charge yields
a word in the span and at least one ordinary nonvanishing coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Letters
open Spaces Charge
variable {D I B : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} {F : Alphabet D} [Fintype B] [DecidableEq B]

omit [DecidableEq I] in
theorem detect {x : B → I} {f : Table D B} (m : f ∈ on F B)
    (n : S.read x f ≠ 0) : ∃ G : Diagram F B, S.read x G.eval ≠ 0 := by
  by_contra! k
  apply n
  have h : on F B ≤ LinearMap.ker (S.read x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G,rfl⟩
    exact LinearMap.mem_ker.mpr (k G)
  exact LinearMap.mem_ker.mp (h m)

theorem necessary (G : Diagram F B) {x : B → I} (n : S.read x G.eval ≠ 0) :
    total S.τ x ∈ S.charges F := by
  unfold Diagram.eval at n
  rw [S.summands,map_sum] at n
  obtain ⟨a,_,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  rw [map_smul,smul_eq_mul,S.delta] at t
  have k := right_ne_zero_of_mul t
  split at k
  · subst x
    exact output G a (left_ne_zero_of_mul t)
  exact (k rfl).elim

theorem Projectors.nonzero (p : S.Projectors F) (x : B → I) :
    (∃ G : Diagram F B, S.read x G.eval ≠ 0) ↔ total S.τ x ∈ S.charges F := by
  constructor
  · rintro ⟨G,h⟩
    exact necessary G h
  · intro k
    exact detect (p.lift k) (by rw [S.delta,ite_eq_left rfl];exact one_ne_zero)

theorem Projectors.word (p : S.Projectors F) (x : B → I) :
    S.Has F x ↔ total S.τ x ∈ S.charges F :=
  ⟨fun h => (p.nonzero x).mp (detect h (by rw [S.delta,ite_eq_left rfl];exact one_ne_zero)),
   p.lift⟩

theorem supported {f : Table D B} (m : f ∈ on F B) {x : B → I} (n : S.read x f ≠ 0) :
    total S.τ x ∈ S.charges F := by
  obtain ⟨G,k⟩ := detect m n
  exact necessary G k

theorem Projectors.membership (p : S.Projectors F) (f : Table D B) :
    f ∈ on F B ↔ ∀ x, S.read x f ≠ 0 → total S.τ x ∈ S.charges F := by
  refine ⟨fun m _ n => supported m n,fun h => ?_⟩
  rw [← S.expand f]
  refine Submodule.sum_mem _ (fun x _ => ?_)
  by_cases k : S.read x f=0
  · rw [k,zero_smul]; exact Submodule.zero_mem _
  exact (on _ _).smul_mem _ (p.lift (h _ k))

omit [DecidableEq B] in
theorem Projectors.support (p : S.Projectors F) (B : Type) [Fintype B] :
    on F B = Submodule.span ℂ (S.word '' {x : B → I | total S.τ x ∈ S.charges F}) := by
  classical
  apply le_antisymm
  · intro f m
    rw [← S.expand f]
    refine Submodule.sum_mem _ (fun x _ => ?_)
    by_cases k : S.read x f=0
    · rw [k,zero_smul];exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,supported m k,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,m,rfl⟩
    exact p.lift m

end Holant.Framework.Letters
