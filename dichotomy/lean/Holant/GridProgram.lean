import Holant.ExponentGrid
import Holant.MachineMonomial
import Holant.TablePower

/-! Arithmetic programs for the fixed word grid and its conjugate.
Samples use the same base expansion as monomial filters. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Holant.Oracle
open Holant.Interpolation Matrix

def digits (N t : ℕ) (k : Fin ((N+1)^t)) (i : Fin t) : Fin (N+1) :=
  ⟨place (N+1) k.val i.val,Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem digits_surjective (N t : ℕ) : Function.Surjective (digits N t) := by
  intro v
  obtain ⟨k,hk⟩ := positions (N+1) (Nat.succ_pos _) (fun i => (v i).val) (fun i => (v i).isLt)
  exact ⟨k,funext (fun i => Fin.ext (hk i))⟩

variable {D E I : Type} [Fintype D] [DecidableEq D]
  {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {A : Type} [CommRing A] {d : ℕ} {B : Frame d A} {φ : A →+* ℂ}
  {r N : X → ℕ}

theorem Exact.mapped_power (σ : ℂ →+* ℂ) (M : Matrix D D ℂ)
    (h : ∀ i j, Fractional φ (σ (M i j))) (hr : Unary ε ok enc r)
    (i j : D) : Exact ε ok enc B φ (fun x => σ ((M ^ r x) i j)) := by
  apply (Exact.matrix_power (M := fun _ => σ.mapMatrix M)
    (fun s t => Exact.constant enc B (h s t)) hr i j).cong
  intro x
  change (σ.mapMatrix M ^ r x) i j = σ.mapMatrix (M ^ r x) i j
  rw [map_pow]

theorem Exact.run_grid (σ : ℂ →+* ℂ) (l : List (Matrix D D ℂ)) (V : Matrix D E ℂ)
    (hl : ∀ M ∈ l, ∀ i j, Fractional φ (σ (M i j)))
    (hv : ∀ i j, Fractional φ (σ (V i j)))
    (e : (x : X) → Fin l.length → Fin (N x+1))
    (he : ∀ u, Unary ε ok enc (fun x => (e x u).val)) (i : D) (j : E) :
    Exact ε ok enc B φ (fun x => σ ((grid (N x) l (e x) * V) i j)) := by
  induction l generalizing i with
  | nil =>
    simp only [grid,Matrix.one_mul]
    exact Exact.constant enc B (hv i j)
  | cons a l ih =>
    let f := fun x => Fin.tail (e x)
    have g (p : D) := ih (fun M hM => hl M (List.mem_cons_of_mem _ hM))
      f (fun u => he u.succ) p
    have t (p : D) := Exact.mapped_power (B := B) σ a
      (hl a List.mem_cons_self) (he 0) i p
    apply (Exact.sum_fixed (u := fun x p => σ ((a ^ (e x 0).val) i p) *
      σ ((grid (N x) l (f x) * V) p j)) (fun p => (t p).mul (g p))).cong
    intro x
    rw [grid,Matrix.mul_assoc,Matrix.mul_apply,map_sum]
    simp only [map_mul,f]

theorem Exact.grid_list (σ : ℂ →+* ℂ) (l : List (Matrix D D ℂ)) (V : Matrix D E ℂ)
    (hl : ∀ M ∈ l, ∀ i j, Fractional φ (σ (M i j)))
    (hv : ∀ i j, Fractional φ (σ (V i j))) (hn : Unary ε ok enc N) (p : D × E) :
    Exact ε ok (atIndex enc (fun x => (N x+1)^l.length)) B φ (fun y =>
      σ (tab (grid (N y.1) l (digits (N y.1) l.length y.2) * V) p)) := by
  let m := fun x => (N x+1)^l.length
  have k := Unary.index (ε := ε) (ok := ok) enc m
  have b := (hn.add (.const _ 1)).atBase m
  exact Exact.run_grid (N := fun y : Range m => N y.1) σ l V hl hv
    (fun y => digits (N y.1) l.length y.2) (fun u => (k.div (b.pow u.val)).mod b) p.1 p.2

theorem digits_expansion {n t N : ℕ} (w : (Fin t → Fin (N+1)) → I → ℂ)
    (v : I → ℂ) (h : ∃ c : (Fin t → Fin (N+1)) → ℂ, ∑ i, (c i : ℂ) • power n (w i) = power n v) :
    ∃ c : Fin ((N+1)^t) → ℂ,
      ∑ k, c k • power n (w (digits N t k)) = power n v := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  have hsub : Set.range (fun i => power n (w i)) ⊆
      Set.range (fun k => power n (w (digits N t k))) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := digits_surjective N t i
    exact ⟨k,rfl⟩
  exact Submodule.span_mono hsub ((Submodule.mem_span_range_iff_exists_fun ℂ).mpr h)

end Holant.Oracle
