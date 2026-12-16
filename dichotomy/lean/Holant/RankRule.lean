import Holant.RankWire

/-! A single rule connects rank interpolation to any simultaneous
network evaluator. Every extension keeps the original cone and a common
number field, possibly enlarged by finitely many algebraic entries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix Channel.Register
variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Carr (R : Submonoid (Mat D)) := (R : Set (Mat D))

structure Rule (E : Set (Mat D) → Prop) : Prop where
  restrict : ∀ {S T}, E S → T ⊆ S → E T
  extend : ∀ {R : Submonoid (Mat D)} {A B : Mat D}, E (Carr R) → Common (Carr R) →
    A ∈ R → Step (Carr R) A B → Alg B → E (Carr (enlarge R B))

variable {R : Submonoid (Mat D)} {E : Set (Mat D) → Prop} {P V U : Mat D}

structure Source (E : Set (Mat D) → Prop) (R : Submonoid (Mat D)) : Prop where
  rule : Rule E
  eval : E (Carr R)
  field : Common (Carr R)

namespace Source

theorem adjoin (s : Source E R) (hv : V ∈ R) (h : Step (Carr R) V U) (hu : Alg U) :
    Source E (enlarge R U) :=
  ⟨s.rule,s.rule.extend s.eval s.field hv h hu,(s.field.insert hu).monoid⟩

theorem supported (s : Source E R) (hp : P*P = P) (hm : P ∈ R) (h₁ : P*U = U)
    (h₂ : U*P = U) (ht : Through P U) (hc : Seen R U) (hu : Alg U) :
    Source E (enlarge R U) := by
  obtain ⟨K,hK,h⟩ := s.field
  exact s.adjoin hm (supported_step K R (over h) hp hm h₁ h₂ ht hc) hu

theorem project (s : Source E R) (hp : P * P = P) (hv : V ∈ R)
    (h₁ : P*V = V) (h₂ : V*P = V) (ht : Through P V) (ha : Alg P) :
    Source E (enlarge R P) :=
  s.adjoin hv (from_supported (Carr R) hv hp h₁ h₂ ht) ha

theorem alg_sandwich (s : Source E R) (hv : V ∈ R) (ha : Alg P) : Alg (V * P * V) := by
  have g := (s.field.insert ha).monoid
  exact g.alg _ ((enlarge R P).mul_mem ((enlarge R P).mul_mem (le_enlarge R P hv)
    (mem_enlarge R P)) (le_enlarge R P hv))

theorem compressed (s : Source E R) (hp : P*P = P) (hn : P ≠ 0)
    (hc : Seen R P) (ha : Alg P) :
    ∃ T : Submonoid (Mat D), R ≤ T ∧ Source E T ∧ (∀ M ∈ T, Seen R M) ∧
      ∃ Q ∈ T, Q*Q = Q ∧ Nonempty (Wire R P Q) := by
  obtain ⟨K,hK,h⟩ := s.field
  obtain ⟨A,hA,hs,ht,hr⟩ := prescribed K R (over h) hp hn hc
  let V := A * P * A
  let L := enlarge R V
  have hv : Seen R V := hs.seen hA
  have sl : Source E L := s.adjoin hA hs (s.alg_sandwich hA ha)
  obtain ⟨J,hJ,h₀⟩ := sl.field.insert ha
  have h₁ (M) (hm : M ∈ L) := h₀ M (Or.inr hm)
  obtain ⟨B,hB,Q,hQ,hq,he,hi,hb⟩ := physical L h₁ hp hn (seen_mono (le_enlarge R V) hc)
    (mem_enlarge R V) ht hr
  have hq' : Alg Q := Common.alg (S := {Q}) ⟨J,hJ,by simpa using hQ⟩ Q (Set.mem_singleton _)
  have hq₀ : Seen L Q := hb.seen hB
  refine ⟨enlarge L Q,(le_enlarge R V).trans (le_enlarge L Q),sl.adjoin hB hb hq',
    fun _ hm => seen_back hv (seen_back hq₀ (seen hm)),Q,mem_enlarge L Q,hq,?_⟩
  exact wire hp ht hr (h₀ P (Or.inl rfl)) hQ (h₁ V (mem_enlarge R V)) hc (seen_back hv hq₀)
    hv he hi

end Source
end Holant.Rank
