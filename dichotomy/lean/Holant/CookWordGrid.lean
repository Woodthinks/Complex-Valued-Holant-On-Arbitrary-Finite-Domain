import Holant.CookMarked
import Holant.CookStretchProgram

/-!
# Word substitution on typed wires

Each grid point is compiled to an ordinary directed diagram. The lists
of powers and the right-hand factor are fixed. All exponents may vary
with the input, and the degree of the contraction is the actual number
of marked occurrences.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Interpolation

variable {C L D X : Type} {A : Bundle C} [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D]
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {T : L → Gate A D} {R : Presentation ℂ}

def internal (idle head : L) : Option L → Option L
  | none => some head
  | some _ => some idle

theorem Net.peel (G : Net A (Option L)) {idle : L} (one : T idle = 1)
    (a : L) (k : ℕ) (V : Gate A D) :
    (G.stretch k (internal idle a) id).value (marked T V) =
      G.value (marked T ((T a)^k * V)) := by
  rw [Net.value_stretch]
  apply congrArg G.value
  funext i
  cases i <;> simp [internal,marked,one]

namespace Solver

theorem query_grid (s : Solver ε ok R T) {idle : L} (one : T idle = 1)
    (l : List (Gate A D)) (hl : ∀ M ∈ l, M ∈ Set.range T)
    {V : Gate A D} (hv : V ∈ Set.range T)
    {N : X → ℕ} (e : (x : X) → Fin l.length → Fin (N x+1))
    (he : ∀ i, Unary ε ok enc (fun x => (e x i).val))
    {G : X → Net A (Option L)} (h : Available ε ok enc G) :
    Exact ε ok enc R.basis R.map (fun x =>
      (G x).value (marked T (grid (N x) l (e x) * V))) := by
  induction l generalizing G with
  | nil =>
    obtain ⟨j,rfl⟩ := hv
    simp only [grid,Matrix.one_mul]
    apply (s _ (h.retag (fun q => q.getD j))).cong
    intro x
    rw [Net.value_retag]
    apply congrArg (G x).value
    funext q
    cases q <;> rfl
  | cons M l ih =>
    obtain ⟨a,rfl⟩ := hl M List.mem_cons_self
    have p := ih (fun B hB => hl B (List.mem_cons_of_mem _ hB))
      (fun x => Fin.tail (e x)) (fun i => he i.succ)
      (h.stretch (he 0) (internal idle a) id)
    apply p.cong
    intro x
    rw [Net.peel _ one,grid,Matrix.mul_assoc]

theorem adjoin_grid (s : Solver ε ok R T) {idle : L} (one : T idle = 1)
    (l : List (Gate A D)) (hl : ∀ M ∈ l, M ∈ Set.range T ∧ Includes R.map M)
    {V : Gate A D} (hv : V ∈ Set.range T ∧ Includes R.map V)
    (U : Gate A D) (hu : ∀ i j, Fractional R.map (U i j))
    (span : ∀ q, ∃ c : (Fin l.length → Fin (Interpolation.width (State A D) (State A D) q+1)) → ℂ,
      ∑ e, c e • power q (tab (grid (Interpolation.width (State A D) (State A D) q) l e * V)) =
        power q (tab U)) :
    Solver ε ok R (marked T U) := by
  intro X enc G h
  have f := Exact.interpolate_grid (B := R.basis) R.injective h.count l V U
    (fun x => (G x).test T) (fun M hm => (hl M hm).2) hv.2 hu span (by
      intro Y code a N e ha he
      apply (query_grid s one l (fun M hm => (hl M hm).1) hv.1 e he (h.read a ha)).cong
      intro y
      exact ((G (a y)).test_value _ _).symm)
  exact f.cong (fun x => (G x).test_value T U)

theorem adjoin_products (s : Solver ε ok R T) {idle : L} (one : T idle = 1)
    (l : List (Gate A D)) (hl : ∀ M ∈ l, M ∈ Set.range T ∧ Includes R.map M)
    {V : Gate A D} (hv : V ∈ Set.range T ∧ Includes R.map V)
    (U : Gate A D) (hu : ∀ i j, Fractional R.map (U i j))
    (mem : tab U ∈ cone (Set.range fun a : ↥(products l) => tab (a.val * V))) :
    Solver ε ok R (marked T U) :=
  adjoin_grid s one l hl hv U hu (grid_expansion l V mem)

end Solver
end Holant.Cook.Directed
