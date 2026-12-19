import Holant.ChannelFlagOrientation

/-! Explicit physical coordinates shared by the two ends of each edge. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Profile
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

structure PortFrame (D : Type) where
  J : Type
  I : Type
  T : J → I → Type
  mark : ∀ j i,T j i → D
  matrix : Matrix D (Σ j,Config (T j)) ℂ

def readSide (s : Bool) (x : ℂ) := if s then star x else x

def record {W : N.Profile p} (A : W.Diagonal r) (F : W.Frames)
    (U : Op D) (s : Bool) : PortFrame D :=
  ⟨W.J,W.L.I,W.L.T,A.mark,(U * basis F).map (readSide s)⟩

variable {t : N.Sources} {W : N.Profile t.val} (F : W.Frames)

def reverseSlots (F : W.Frames) : (W.reverse (t := t)).Frames :=
  fun j i => FiniteForm.opposite (F j i)

theorem reverse_basis (x : D) (a : W.Index) :
    basis (reverseSlots (t := t) F) (N.e t.val x) a = star (basis F x a) := by
  let j := a.1
  let R : Matrix D (Config (W.L.T j)) ℂ := (W.reverse (t := t)).L.V j
  have e (b : Config (W.L.T j)) : R (N.e t.val x) b = star (W.L.V j x b) :=
    reverse_entry (N.e t.val) (W.L.V j) x b
  let H : Op (Config (W.L.T j)) := gate (reverseSlots (t := t) F) j
  change (R * Hᴴ) (N.e t.val x) a.2 =
    star ((W.L.V j * (gate F j)ᴴ) x a.2)
  rw [Matrix.mul_apply,Matrix.mul_apply,star_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [e,star_mul',Matrix.conjTranspose_apply,Matrix.conjTranspose_apply]
  apply congrArg (star (W.L.V j x b) * ·)
  apply congrArg star
  change (∏ i,(FiniteForm.opposite (F j i)).val (a.2 i) (b i)) =
    star (∏ i,(F j i).val (a.2 i) (b i))
  rw [star_prod]
  rfl

theorem reverse_record (A : W.Diagonal r) (he : N.e t.val = Equiv.refl D)
    (U : Op D) (s : Bool) :
    record (A.reverse (t := t)) (reverseSlots (t := t) F) Uᴴᵀ (!s) = record A F U s := by
  have hm : (A.reverse (t := t)).mark = A.mark := by
    funext j i x
    change W.J at j
    change W.L.I at i
    change W.L.T j i at x
    exact r.names.opposite t (A.label j (Function.update (Classical.arbitrary (Config (W.L.T j))) i x))
  unfold record
  rw [hm]
  congr 1
  ext i j
  change W.Index at j
  have h : (Uᴴᵀ * basis (reverseSlots (t := t) F)) i j = star ((U * basis F) i j) := by
    erw [Matrix.mul_apply,Matrix.mul_apply,star_sum]
    refine sum_congr rfl fun x _ => ?_
    have e := reverse_basis (t := t) F x j
    rw [he,Equiv.refl_apply] at e
    rw [Matrix.transpose_apply,Matrix.conjTranspose_apply,e,star_mul']
  change readSide (!s) ((Uᴴᵀ * basis (reverseSlots (t := t) F)) i j) = readSide s ((U * basis F) i j)
  rw [h]
  cases s <;> simp [readSide]

end Holant.Pauli.Sites.Profile
