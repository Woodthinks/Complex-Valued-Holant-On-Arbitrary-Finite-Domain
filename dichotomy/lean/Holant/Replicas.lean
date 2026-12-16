import Holant.Network
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators

/-!
# Synchronization on a common Holant wiring

Each internal edge carries a tuple of independent states. The label at
each vertex is shared across replicas, and the local weights multiply.
The boundary is left open, so the identities also apply to gadgets.
-/

set_option autoImplicit false

namespace Holant
namespace Wiring

variable {I V E B D J R : Type} {r : I → ℕ} (G : Wiring r V E B)
variable [Fintype J] [CommSemiring R]

/-- A synchronized signature indexed by a tuple of edge states. -/
def synchronize (f : J → (i : I) → (Fin (r i) → D) → R)
    (i : I) (x : Fin (r i) → J → D) : R :=
  ∏ j, f j i (fun k => x k j)

/-- Exchange the edge index with the replica index. -/
def transpose (E J D : Type) : (E → J → D) ≃ (J → E → D) where
  toFun u j e := u e j
  invFun u e j := u j e
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype J] in
theorem port_replica (u : E → J → D) (x : B → J → D) (v : V) (j : J) :
    (fun k => G.port u x v k j) =
      G.port (fun e => u e j) (fun b => x b j) v := by
  funext k
  unfold port
  cases G.pin ⟨v,k⟩ <;> rfl

variable [Fintype V]

theorem term_synchronize (f : J → (i : I) → (Fin (r i) → D) → R)
    (u : E → J → D) (x : B → J → D) :
    G.term (synchronize f) u x =
      ∏ j, G.term (f j) (fun e => u e j) (fun b => x b j) := by
  unfold term synchronize
  rw [Finset.prod_comm]
  simp only [port_replica]

variable [Fintype E] [DecidableEq E] [Fintype D]

/-- The product of the evaluations is obtained by *one* evaluation on
the common wiring. The tables can be different for each replica. -/
theorem eval_synchronize [DecidableEq J] (f : J → (i : I) → (Fin (r i) → D) → R)
    (x : B → J → D) :
    G.eval (synchronize f) x = ∏ j, G.eval (f j) (fun b => x b j) := by
  unfold eval
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (transpose E J D) _ _ (fun u => G.term_synchronize f u x)

noncomputable section

def conjugate (f : (i : I) → (Fin (r i) → D) → ℂ) (i : I) (u : Fin (r i) → D) :=
  star (f i u)

theorem eval_conjugate (f : (i : I) → (Fin (r i) → D) → ℂ) (x : B → D) :
    G.eval (conjugate f) x = star (G.eval f x) := by
  simp only [eval,term,conjugate,star_sum,star_prod]

/-- The true block gives the three ket copies, the false block the bra copies. -/
abbrev Replica := Bool × Fin 3

def six (f : (i : I) → (Fin (r i) → D) → ℂ) :
    (i : I) → (Fin (r i) → Replica → D) → ℂ :=
  synchronize (fun j : Replica => if j.1 then f else conjugate f)

/-- Group six boundary assignments into a single tuple at each port. -/
def bundle (a b c d e z : B → D) : B → Replica → D :=
  fun p j =>
    if j.1 then ![a p,b p,c p] j.2 else ![d p,e p,z p] j.2

def mixed {X : Type} (h : X → ℂ) (a b c d e z : X) : ℂ :=
  (h a * star (h d)) * (h b * star (h e)) * (h c * star (h z))

/-- Six copies realize the mixed tensor of the boundary value, with
the arguments ordered as ket, ket, ket, bra, bra, bra. -/
theorem eval_six (f : (i : I) → (Fin (r i) → D) → ℂ) (a b c d e z : B → D) :
    G.eval (six f) (bundle a b c d e z) = mixed (G.eval f) a b c d e z := by
  unfold six
  rw [eval_synchronize,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Fin.prod_univ_three,ite_true,Bool.false_eq_true,ite_false,eval_conjugate]
  change G.eval f a * G.eval f b * G.eval f c *
    (star (G.eval f d) * star (G.eval f e) * star (G.eval f z)) = _
  unfold mixed
  ac_rfl

/-- Reindexing the boundary, for example along the three-bundle
identification of a boundary word with an element of X × Y × Z. -/
theorem eval_six_pullback {X : Type} (f : (i : I) → (Fin (r i) → D) → ℂ)
    (φ : X → B → D) :
    (fun a b c d e z => G.eval (six f) (bundle (φ a) (φ b) (φ c) (φ d) (φ e) (φ z))) =
      mixed (G.eval f ∘ φ) := by
  funext a b c d e z
  exact G.eval_six f _ _ _ _ _ _

omit [Fintype D] in
/-- The tuple representation also covers every boundary assignment of
the synchronized network. -/
theorem bundle_eta (u : B → Replica → D) :
    bundle (fun p => u p (true,0)) (fun p => u p (true,1)) (fun p => u p (true,2))
      (fun p => u p (false,0)) (fun p => u p (false,1)) (fun p => u p (false,2)) = u := by
  funext p j
  rcases j with ⟨b,k⟩
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))) k <;>
    cases b <;> rfl

omit [Fintype D] in
/-- Bare equality wires remain equality wires on the replicated domain. -/
theorem six_equality [DecidableEq D] (F : Alphabet D) (x : Fin 2 → Replica → D) :
    six F.table none x = if x 0 = x 1 then 1 else 0 := by
  unfold six synchronize
  by_cases hx : x 0 = x 1
  · rw [ite_eq_left hx]
    apply Finset.prod_eq_one
    intro j _
    cases he : j.1 <;> simp [he,conjugate,Alphabet.table,hx]
  · rw [ite_eq_right hx]
    have nd : ∃ j, x 0 j ≠ x 1 j := by
      by_contra h
      exact hx (funext fun j => Classical.byContradiction (fun hj => h ⟨j,hj⟩))
    obtain ⟨j,hj⟩ := nd
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases he : j.1 <;> simp [he,conjugate,Alphabet.table,hj]

end

noncomputable section

def conjugation : ℂ →ₐ[ℚ] ℂ where
  toRingHom := starRingEnd ℂ
  commutes' := by intro q; simp

/-- Synchronizing the given finite alphabet retains algebraic weights. -/
def replicated (F : Alphabet D) : Alphabet (Replica → D) where
  count := F.count
  arity := F.arity
  entry := six F.entry
  algebraic i x := by
    unfold six synchronize
    rw [Fintype.prod_prod_type,Fintype.prod_bool]
    simp only [Fin.prod_univ_three,ite_true,Bool.false_eq_true,ite_false,conjugate]
    refine IsAlgebraic.mul (IsAlgebraic.mul (IsAlgebraic.mul ?_ ?_) ?_)
      (IsAlgebraic.mul (IsAlgebraic.mul ?_ ?_) ?_)
    all_goals first | exact F.algebraic _ _
                    | exact IsAlgebraic.algHom conjugation (F.algebraic _ _)

/-- Read the enlarged alphabet with the original labels and port types. -/
def copied [DecidableEq D] (F : Alphabet D) :
    (i : F.Label) → (Fin (F.degree i) → Replica → D) → ℂ
  | none, x => (replicated F).table none x
  | some i, x => (replicated F).table (some i) x

omit [Fintype D] in
theorem replicated_table [DecidableEq D] (F : Alphabet D) :
    copied F = six F.table := by
  funext i x
  cases i with
  | none => exact (six_equality F x).symm
  | some i => rfl

/-- The same diagram, changing only its alphabet, realizes the mixed tensor. -/
theorem replicated_diagram [DecidableEq D] {F : Alphabet D} (g : Diagram F B)
    (a b c d e z : B → D) :
    g.graph.eval (copied F) (bundle a b c d e z) = mixed g.eval a b c d e z := by
  rw [replicated_table]
  exact g.graph.eval_six F.table a b c d e z

end


end Wiring
end Holant
