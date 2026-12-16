import Holant.RankBasic
import Holant.ExponentGrid

/-! Word interpolation on an image. All auxiliary invertible matrices
are removed before any grid point is queried. Only agreement after the
right input is used, and the extension can act freely off that image. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

def Agrees (A U V : Mat D) := ∃ H, U * A = A * H ∧ V * A = A * H

def Step (S : Set (Mat D)) (V T : Mat D) : Prop :=
  ∃ l : List (Mat D), (∀ M ∈ l, M ∈ S) ∧
    tab T ∈ cone (Set.range fun a : ↥(products l) => tab (a.val * V))

variable {A B C U V W Z : Mat D} {S T : Set (Mat D)}

omit [DecidableEq D] in
theorem Agrees.mul (h : Agrees A U V) (g : Agrees A W Z) : Agrees A (U * W) (V * Z) := by
  obtain ⟨H,h₁,h₂⟩ := h
  obtain ⟨J,g₁,g₂⟩ := g
  exact ⟨H*J,by rw [Matrix.mul_assoc,g₁,← Matrix.mul_assoc,h₁,Matrix.mul_assoc],
    by rw [Matrix.mul_assoc,g₂,← Matrix.mul_assoc,h₂,Matrix.mul_assoc]⟩

theorem Agrees.one (A : Mat D) : Agrees A 1 1 := ⟨1,by simp,by simp⟩

theorem Agrees.pow (h : Agrees A U V) (n : ℕ) : Agrees A (U^n) (V^n) := by
  induction n with
  | zero => simpa using Agrees.one A
  | succ n ih => simpa only [pow_succ] using ih.mul h

omit [DecidableEq D] in
theorem Agrees.action (h : Agrees A U V) (B : Mat D) : U * (A * B) = V * (A * B) := by
  obtain ⟨_,e,f⟩ := h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,f]

variable {R : Submonoid (Mat D)}

theorem follows {H : Set (Mat D)} (h : ∀ U ∈ H, ∃ V ∈ R, Agrees A U V)
    (W : Mat D) (hw : W ∈ Submonoid.closure H) : ∃ Z ∈ R, Agrees A W Z := by
  induction hw using Submonoid.closure_induction with
  | mem a ha => exact h _ ha
  | one => exact ⟨1,R.one_mem,Agrees.one A⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c,hc,e⟩ := ha
    obtain ⟨d,hd,f⟩ := hb
    exact ⟨c*d,R.mul_mem hc hd,e.mul f⟩

theorem block_exchange (l : List (Mat D)) (h : ∀ U ∈ l, ∃ V ∈ R, Agrees A U V) :
    ∃ b : List (Mat D), (∀ V ∈ b, V ∈ R) ∧
      ∀ X ∈ products l, ∃ Y ∈ products b, Agrees A X Y := by
  induction l with
  | nil =>
    refine ⟨[],by simp,?_⟩
    rintro _ (rfl : _ = 1)
    exact ⟨1,Set.mem_singleton _,Agrees.one A⟩
  | cons u l ih =>
    obtain ⟨v,hv,hg⟩ := h u List.mem_cons_self
    obtain ⟨b,hb,he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem u hx))
    refine ⟨v::b,List.forall_mem_cons.mpr ⟨hv,hb⟩,?_⟩
    rintro _ ⟨n,w,hw,rfl⟩
    obtain ⟨z,hz,hg'⟩ := he w hw
    exact ⟨v^n*z,⟨n,z,hz,rfl⟩,(hg.pow n).mul hg'⟩

theorem word_after (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]
    {H : Set (Mat D)} (ho : Over K H) (hu : ∀ U ∈ H, IsUnit U)
    (h : ∀ U ∈ H, ∃ V ∈ R, Agrees A U V)
    (hx : tab W ∈ cone (tab '' H)) (B : Mat D) :
    Step (R : Set (Mat D)) (A * B) (W * (A * B)) := by
  obtain ⟨l,hl,he⟩ := matrix_blocks K ho hu
  obtain ⟨b,hb,hg⟩ := block_exchange l (fun U hU => follows h _ (hl U hU))
  refine ⟨b,hb,?_⟩
  apply right_cone (A * B) _ (he hx)
  rintro M ⟨c,hc,hM⟩
  obtain rfl := tab_inj hM
  obtain ⟨y,hy,hc'⟩ := hg _ hc
  exact subset_cone _ ⟨⟨y,hy⟩,congrArg tab (hc'.action B).symm⟩

theorem Step.span (h : Step S V U) :
    ∃ l : List (Mat D), (∀ M ∈ l, M ∈ S) ∧
      ∀ n, ∃ c : (Fin l.length → Fin (width D D n + 1)) → ℂ,
        ∑ e, c e • power n (tab (grid (width D D n) l e * V)) = power n (tab U) := by
  obtain ⟨l,hl,hg⟩ := h
  exact ⟨l,hl,grid_expansion l V hg⟩

end Holant.Rank
