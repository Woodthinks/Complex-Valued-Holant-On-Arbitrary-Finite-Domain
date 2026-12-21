import Framework.OrdinaryWords

/-! Exact symmetric-power sample size on a bundle. Both the generator diagrams and the constant for their size are fixed before the degree and target are chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Query
open Matrix Interpolation

variable {A D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable {F : Alphabet D}

def bound (X : Type) [Fintype X] (n : ℕ) := (Fintype.card X ^ 2+n-1).choose n

def serial (f : A → Cut.Open F ι) (I : Cut.Open F ι) : List A → Cut.Open F ι
  | [] => I
  | i::w => Cut.serial (f i) (serial f I w)

omit [Fintype D] [DecidableEq D] [DecidableEq ι] in
theorem serial_size (f : A → Cut.Open F ι) (I : Cut.Open F ι) (N : ℕ)
    (h : ∀ i, (f i).vertices ≤ N) (z : I.vertices ≤ N) (w : List A) :
    (serial f I w).vertices ≤ (w.length+1)*N := by
  induction w with
  | nil => simpa [serial]
  | cons i w ih =>
    have e : (serial f I (i::w)).vertices=(f i).vertices+(serial f I w).vertices := by
      simp [serial,Cut.serial,Diagram.ofWiring,Fintype.card_sum]
    rw [e,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h i)

theorem serial_transfer (f : A → Cut.Open F ι) (I : Cut.Open F ι)
    (z : Cut.transfer I=1) (w : List A) :
    Cut.transfer (serial f I w)=word (Cut.transfer ∘ f) w := by
  induction w with
  | nil => exact z
  | cons i w ih =>
    rw [serial,Cut.transfer_serial,ih];rfl

variable (F ι)

theorem generators :
    ∃ (A : Type) (_ : Fintype A) (f : A → Cut.Open F ι),
      (∀ i, IsUnit (Cut.transfer (f i))) ∧
      Rows.boundary (Cut.transfers F ι)={M | tab M ∈ cone
        (Set.range (fun w => tab (word (Cut.transfer ∘ f) w)))} := by
  obtain ⟨A,a,r,k,e⟩ := finite_menu (Coordinates.subfield F) _ (Cut.defined F ι)
  have m (i : A) : ∃ G : Cut.Open F ι, Cut.transfer G=r i := (k i).1
  choose f g using m
  refine ⟨A,a,f,fun i => by rw [g]; exact (k i).2,?_⟩
  rw [show Cut.transfer ∘ f=r from funext g,e]

end Holant.Framework.Query
