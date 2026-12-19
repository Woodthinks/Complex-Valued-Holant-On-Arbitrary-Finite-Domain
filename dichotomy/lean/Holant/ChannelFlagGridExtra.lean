import Holant.ChannelFlagPartialGrid

/-!
# The last sector by subtraction

The sum of coordinate projections is the identity on the original
edge. Hence all active projections determine the last one, and its
only slot exchange is a restricted full swap.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp.PartialGrid

open Matrix Finset Controlled Controlled.Axes Link Pauli Cook.Directed
open scoped Classical Kronecker
variable {J I D : Type} [Fintype D] [DecidableEq D]

def slice (F : Format D) (b : F.Block) : Channel.Op D := extend (F.slot b) 1

theorem resolution (F : Format D) :
    ∑ b, slice F b = 1 := by
  ext x y
  let f : D → ℂ := fun d => (if x = d then 1 else 0) * (if y = d then 1 else 0)
  calc
    _ = ∑ b, ∑ u, f (F.cover ⟨b,u⟩) := by
      simp only [Matrix.sum_apply,slice,extend,Matrix.mul_one,Matrix.mul_apply]
      rfl
    _ = ∑ d,f d := (Fintype.sum_sigma (fun p => f (F.cover p))).symm.trans (F.cover.sum_comp f)
    _ = _ := by simp [f,Matrix.one_apply ]

variable {T : J → I → Type} (e : (Σ j,Word (T j)) ↪ D)
    (m : ∀ j i,T j i → D) (spare : D) [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] [∀ j i,Fintype (T j i)] [∀ j i,DecidableEq (T j i)]
    [∀ j i,Nonempty (T j i)]

def occupied (j : J) : Channel.Op D := extend (slot e j) 1

def unused (b : Tag e) : Channel.Op D :=
  slice (format e m spare) (.inr b)

theorem complement (b : Tag e) :
    unused e m spare b = 1 - ∑ j,occupied e j := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  let g := fun x : J ⊕ Tag e => slice (format e m spare) x
  have h : (∑ x, g x) = 1 := resolution (format e m spare)
  have he : (∑ t : Tag e,g (.inr t)) = g (.inr b) :=
    sum_eq_single_of_mem b (mem_univ _) fun t _ hn => (hn (Subsingleton.elim _ _)).elim
  rw [Fintype.sum_sum_type,he] at h
  exact h

variable {α : Type} {A : Replay.Audience α D} {R : Placement α D D}

theorem display
    (har : ∀ S ∈ A.ctx R,Arithmetic S)
    (hfull : A.double R (Slot.flipGate (Equiv.prodComm D D)))
    (hp : ∀ j,A.single R (occupied e j))
    (hs : ∀ j i,A.double R (gate (slot e j) i ℂ)) :
    Display A R (format e m spare) := by
  have he (b : Tag e) : A.single R (unused e m spare b) := by
    rw [complement]
    intro S hS
    exact (har S hS).sub (S.one _) (S.sum (fun j => hp j S hS))
  constructor
  · intro b
    change Block e at b
    rcases b with j|t
    · exact hp j
    exact he t
  intro b
  change Block e at b
  rcases b with j|t
  · exact hs j
  intro i
  change Unit at i
  let a : Word (fun _ : Unit => Extra e) ↪ D := (format e m spare).slot (.inr t)
  change A.double R (gate a i ℂ)
  have ei : ({i} : Finset Unit) = univ := by ext j; simp [Subsingleton.elim j i]
  let _ : Nonempty (Extra e) := t.property
  rw [← coordinate_exchange,ei,Slot.exchange_all,inc_adjoint]
  have ht : A.single R (inc ℂ a * (inc ℂ a)ᵀ) := by
    have hh : A.single R (extend a 1) := he t
    rwa [extend,Matrix.mul_one] at hh
  intro S hS
  exact S.mul (hfull S hS) (S.pair (ht S hS) (ht S hS))

end Holant.Channel.Filtration.ReplayOp.PartialGrid
