import Holant.ChannelFlagLocalRows
import Holant.ChannelFlagPoint

/-!
# The finite flag LP

Every vertex keeps a mass and a vector of weighted coordinates for each
chart. Only the total mass and the moments of the individual blocks
are identified across vertices.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

namespace Program

open Poly Oracle

variable (G : W → Patch K V)


abbrev Column :=
  Unit ⊕ (Σ e : E, Testers K (V e)) ⊕
    (Σ v : W, (G v).Chart × Option (Σ j : (G v).Occ, (G v).Idx j))

abbrev Place := Σ v : W, (G v).Constraint

abbrev Allowed := ∀ v : W, (G v).Chart → Prop

def scale : Column G := .inl ()
def entry (e : E) (r : Testers K (V e)) : Column G := .inr (.inl ⟨e,r⟩)
def mass (v : W) (b : (G v).Chart) : Column G := .inr (.inr ⟨v,b,none⟩)
def wt (v : W) (b : (G v).Chart) (j : (G v).Occ) (i : (G v).Idx j) : Column G :=
  .inr (.inr ⟨v,b,some ⟨j,i⟩⟩)

variable [∀ e, Finite (V e)] [∀ e, FiniteDimensional K (V e)]

def matrix (A : Allowed G) (z : Place G) : Row (Column G) :=
  (G z.1).rows (A z.1) (atom (scale G)) (fun e r => atom (entry G e r))
    (fun b => atom (mass G z.1 b)) (fun b j i => atom (wt G z.1 b j i)) z.2

def admissible (x : Tuple K V) := ∀ v, (G v).admissible x

def recovered (x : Column G → ℝ) := readout (K := K) (V := V) (x (scale G)) (fun e r => x (entry G e r))

def encode (x : Tuple K V) (c : ∀ v, (G v).Chart) : Column G → ℝ :=
  Sum.elim (fun _ => 1) <| Sum.elim (fun a => record x a.1 a.2) fun a =>
    Option.elim a.2.2 ((G a.1).single (c a.1) a.2.1)
      (fun q => (G a.1).weights x (c a.1) a.2.1 q.1 q.2)

variable [Fintype (Column G)] {G} {A : Allowed G} {x : Column G → ℝ}

omit [∀ e, FiniteDimensional K (V e)] in
theorem matrix_iff : Feasible (matrix G A) x ↔ ∀ v,
    (G v).Distribution (x (scale G)) (fun e r => x (entry G e r))
      (fun b => x (mass G v b)) (fun b j i => x (wt G v b j i)) ∧
    ∀ b, 0 < x (mass G v b) → A v b := by
  have localtest (v : W) : (∀ a, 0 ≤ eval (matrix G A ⟨v,a⟩) x) ↔
      (G v).Distribution (x (scale G)) (fun e r => x (entry G e r))
        (fun b => x (mass G v b)) (fun b j i => x (wt G v b j i)) ∧
      ∀ b, 0 < x (mass G v b) → A v b := by
    simpa only [matrix,Feasible,eval_atom] using (G v).rows_iff (A v) (atom (scale G))
      (fun e r => atom (entry G e r)) (fun b => atom (mass G v b))
      (fun b j i => atom (wt G v b j i)) x
  exact ⟨fun h v => (localtest v).mp (fun a => h ⟨v,a⟩),
    fun h a => (localtest a.1).mpr (h _) a.2⟩

omit [∀ e, FiniteDimensional K (V e)] in
theorem gap_iff (v : W) (b : (G v).Chart) (j : (G v).Occ) {i k : (G v).Idx j} (hik : i ≤ k) :
    0 < eval (matrix G A ⟨v,(G v).marked b j i k⟩) x ↔
      x (wt G v b j i) < x (wt G v b j k) := by
  simpa only [matrix,eval_atom] using (G v).rows_strict (A v) (atom (scale G))
    (fun e r => atom (entry G e r)) (fun b => atom (mass G v b))
    (fun b j i => atom (wt G v b j i)) x b j hik

theorem feasible_encode {y : Tuple K V} (hy : admissible G y) {c : ∀ v, (G v).Chart}
    (hc : ∀ v j, Sorted (y ((G v).edge j)) (c v j))
    (ha : ∀ v, A v (c v)) : Feasible (matrix G A) (encode G y c) := by
  refine matrix_iff.mpr fun v => ⟨(G v).concentrated y (c v) (hy v) (hc v),?_⟩
  intro b hb
  change 0 < (G v).single (c v) b at hb
  by_cases h : b = c v
  · exact h.symm ▸ ha v
  · simp [Patch.single,h] at hb

theorem recover (hx : Feasible (matrix G A) x) (hs : 0 < x (scale G)) :
    admissible G (recovered G x) := fun v => ((matrix_iff.mp hx v).1).admissible hs


end Program

end Holant.Channel.Filtration