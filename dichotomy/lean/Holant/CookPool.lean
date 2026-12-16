import Holant.CookWordGrid

/-!
# Joint availability of a family of transfer matrices

A pool supplies any fixed finite list, with no restriction on its use in
a closed diagram. A supply quantifies over all arithmetic presentations
supporting a finite set of algebraic constants. The latter set can be
enlarged when finitely many new interpolation targets are adjoined.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle
open scoped Classical

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] {A : Bundle C}

def Pool (ε : Bool) (ok : Answer → Prop) (R : Presentation ℂ)
    (S : Set (Gate A D)) : Prop :=
  ∀ ⦃L : Type⦄ [Fintype L] (T : L → Gate A D), (∀ i, T i ∈ S) → Solver ε ok R T

def Supply (ε : Bool) (ok : Answer → Prop) (S : Set (Gate A D)) : Prop :=
  ∃ U : Set ℂ, U.Finite ∧ (∀ z ∈ U, IsAlgebraic ℚ z) ∧
    ∀ R : Presentation ℂ, (∀ z ∈ U, Fractional R.map z) → Pool ε ok R S

def FiniteSupply (ε : Bool) (ok : Answer → Prop) (S : Set (Gate A D)) : Prop :=
  ∀ U : Set (Gate A D), U.Finite → U ⊆ S → Supply ε ok U

variable {ε : Bool} {ok : Answer → Prop} {R : Presentation ℂ}
variable {S T : Set (Gate A D)} {M N : Gate A D}

theorem Solver.pool {L : Type} {t : L → Gate A D} (s : Solver ε ok R t) :
    Pool ε ok R (Set.range t) := by
  intro I _ U hU
  choose a ha using hU
  exact (funext ha : (fun j => t (a j)) = U) ▸ s.retag a

namespace Pool

theorem restrict (s : Pool ε ok R S) (e : T ⊆ S) : Pool ε ok R T :=
  fun {_} _ U hU => s U (fun i => e (hU i))

theorem extend (s : Pool ε ok R S) (u : ∀ M ∈ T,
    ∀ V : Set (Gate A D), S ⊆ V → Pool ε ok R V → Pool ε ok R (insert M V)) :
    Pool ε ok R T := by
  have add (U : Finset (Gate A D)) (h : ∀ M ∈ U, M ∈ T) :
      Pool ε ok R ((U : Set (Gate A D)) ∪ S) := by
    induction U using Finset.induction_on with
    | empty => rw [Finset.coe_empty,Set.empty_union]; exact s
    | insert a U ha ih =>
      have p := u a (h a (Finset.mem_insert_self _ _)) ((U : Set (Gate A D)) ∪ S)
        Set.subset_union_right (ih (fun m hm => h m (Finset.mem_insert_of_mem hm)))
      rw [Finset.coe_insert,Set.insert_union]
      exact p
  intro L _ U hU
  apply add (Finset.univ.image U) _ U
  · exact fun i => Or.inl (Finset.mem_image_of_mem U (Finset.mem_univ i))
  · intro M hM
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hM
    exact hU i

variable [DecidableEq D]

theorem insert_mul (s : Pool ε ok R S) (one : 1 ∈ S) (m : M ∈ S) (n : N ∈ S) :
    Pool ε ok R (insert (M*N) S) := by
  intro L _ U hU
  let b := fun i => if U i = M*N then N else U i
  let a := fun i => if U i = M*N then M else 1
  let t := fun p : Bool × L => if p.1 then b p.2 else a p.2
  have src : Solver ε ok R t := by
    apply s
    rintro ⟨_|_,i⟩
    · change a i ∈ S
      unfold a
      split <;> assumption
    · change b i ∈ S
      unfold b
      split
      · exact n
      · exact (hU i).resolve_left (by assumption)
  intro X enc G h
  apply (src _ (h.stretch (.const enc 1) (fun i => (false,i)) (fun i => (true,i)))).cong
  intro x
  rw [Net.value_stretch]
  apply congrArg (G x).value
  funext i
  by_cases e : U i = M*N <;> simp [t,a,b,e]

theorem monoid (s : Pool ε ok R S) (one : 1 ∈ S) :
    Pool ε ok R (Submonoid.closure S : Set (Gate A D)) := by
  apply s.extend
  intro M h
  change M ∈ Submonoid.closure S at h
  induction h using Submonoid.closure_induction with
  | mem a ha => exact fun _ h₀ p => p.restrict (Set.insert_subset (h₀ ha) Set.Subset.rfl)
  | one => exact fun _ h₀ p => p.restrict (Set.insert_subset (h₀ one) Set.Subset.rfl)
  | mul a b _ _ ia ib =>
    intro V hV v
    have pa := ia V hV v
    have pb := ib _ (hV.trans (Set.subset_insert _ _)) pa
    have sub : V ⊆ insert b (insert a V) := by intro x hx; exact Or.inr (Or.inr hx)
    exact (pb.insert_mul (sub (hV one)) (Or.inr (Or.inl rfl)) (Or.inl rfl)).restrict
      (Set.insert_subset_insert sub)

end Pool

theorem Supply.restrict (s : Supply ε ok S) (e : T ⊆ S) : Supply ε ok T := by
  obtain ⟨U,hU,alg,p⟩ := s
  exact ⟨U,hU,alg,fun R h => (p R h).restrict e⟩

theorem Supply.finite (s : Supply ε ok S) : FiniteSupply ε ok S :=
  fun _ _ e => s.restrict e

theorem Supply.monoid [DecidableEq D] (s : Supply ε ok S) (one : 1 ∈ S) :
    Supply ε ok (Submonoid.closure S : Set (Gate A D)) := by
  obtain ⟨U,hU,alg,p⟩ := s
  exact ⟨U,hU,alg,fun R h => (p R h).monoid one⟩

theorem Supply.obtain_pool (s : Supply ε ok S) :
    ∃ R : Presentation ℂ, Pool ε ok R S := by
  obtain ⟨U,hU,alg,p⟩ := s
  obtain ⟨R,h⟩ := Presentation.of_finite U hU alg
  exact ⟨R,p R h⟩

end Holant.Cook.Directed
