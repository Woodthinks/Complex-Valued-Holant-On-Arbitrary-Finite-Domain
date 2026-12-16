import Holant.CookPool
import Holant.Replicas

/-!
# Finite simultaneous extension by word interpolation

The matrices chosen for a word grid are independent of the input size.
Their entries and conjugates, and the entries of the target, contribute
only finitely many new algebraic constants to the arithmetic presentation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Interpolation
open scoped Classical

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {A : Bundle C}
variable {ε : Bool} {ok : Answer → Prop} {R : Presentation ℂ}
variable {S : Set (Gate A D)} {V U : Gate A D}

theorem Pool.insert_grid (s : Pool ε ok R S) (one : 1 ∈ S)
    (l : List (Gate A D)) (hl : ∀ M ∈ l, M ∈ S ∧ Includes R.map M)
    (hv : V ∈ S ∧ Includes R.map V) (hu : ∀ i j, Fractional R.map (U i j))
    (span : ∀ q, ∃ c : (Fin l.length → Fin (Interpolation.width (State A D) (State A D) q+1)) → ℂ,
      ∑ e, c e • power q (tab (grid (Interpolation.width (State A D) (State A D) q) l e * V)) =
        power q (tab U)) :
    Pool ε ok R (insert U S) := by
  intro L _ T hT
  let J := Option (Option (Fin l.length ⊕ L))
  let B : J → Gate A D
    | none => 1
    | some none => V
    | some (some (.inl i)) => l.get i
    | some (some (.inr i)) => if T i = U then 1 else T i
  have h : Solver ε ok R B := by
    apply s
    rintro (_|(_|(i|i)))
    · exact one
    · exact hv.1
    · exact (hl _ (List.get_mem _ i)).1
    · by_cases e : T i = U
      · simpa [B,e] using one
      · simpa [B,e] using (hT i).resolve_left e
  have k (M) (hm : M ∈ l) : M ∈ Set.range B ∧ Includes R.map M := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    exact ⟨⟨some (some (.inl i)),hi⟩,(hl M hm).2⟩
  have p : Solver ε ok R (marked B U) := h.adjoin_grid (idle := none) rfl l k
    (V := V) ⟨⟨some none,rfl⟩,hv.2⟩ U hu span
  apply p.pool T
  intro i
  by_cases e : T i = U
  · exact ⟨none,e.symm⟩
  · exact ⟨some (some (some (.inr i))),by simp [marked,B,e]⟩

def Algebraic (M : Gate A D) : Prop := ∀ i j, IsAlgebraic ℚ (M i j)

theorem Supply.insert_grid (s : Supply ε ok S) (one : 1 ∈ S)
    (l : List (Gate A D)) (hl : ∀ M ∈ l, M ∈ S ∧ Algebraic M)
    (hv : V ∈ S ∧ Algebraic V) (hu : Algebraic U)
    (span : ∀ q, ∃ c : (Fin l.length → Fin (Interpolation.width (State A D) (State A D) q+1)) → ℂ,
      ∑ e, c e • power q (tab (grid (Interpolation.width (State A D) (State A D) q) l e * V)) =
        power q (tab U)) :
    Supply ε ok (insert U S) := by
  obtain ⟨K,fin,alg,old⟩ := s
  let t := U :: V :: l
  let vals := fun p : Fin t.length × State A D × State A D => t.get p.1 p.2.1 p.2.2
  let E := Set.range vals
  have hf : E.Finite := Set.finite_range _
  have ha : ∀ z ∈ E, IsAlgebraic ℚ z := by
    rintro _ ⟨⟨i,a,b⟩,rfl⟩
    have h : Algebraic (t.get i) := by
      have h := List.get_mem t i
      rcases List.mem_cons.mp h with q|r
      · exact q.symm ▸ hu
      rcases List.mem_cons.mp r with q|r
      · exact q.symm ▸ hv.2
      · exact (hl _ r).2
    exact h a b
  refine ⟨K ∪ (E ∪ star '' E),fin.union (hf.union (hf.image _)),?_,?_⟩
  · rintro z (hz|hz|⟨w,hw,rfl⟩)
    · exact alg z hz
    · exact ha z hz
    · exact IsAlgebraic.algHom Wiring.conjugation (ha w hw)
  intro R inc
  have fits (M : Gate A D) (hm : M ∈ t) : Includes R.map M := by
    intro i j
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hm
    have z : t.get k i j ∈ E := ⟨(k,i,j),rfl⟩
    exact ⟨inc _ (Or.inr (Or.inl z)),inc _ (Or.inr (Or.inr ⟨_,z,rfl⟩))⟩
  apply (old R (fun z hz => inc z (Or.inl hz))).insert_grid one l _ _
    (fun i j => (fits U List.mem_cons_self i j).1) span
  · exact fun M hm => ⟨(hl M hm).1,fits M (by simp [t,hm])⟩
  · exact ⟨hv.1,fits V (by simp [t])⟩

end Holant.Cook.Directed
