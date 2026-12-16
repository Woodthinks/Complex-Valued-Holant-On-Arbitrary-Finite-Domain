import Holant.PowerGram
import Holant.TableField

/-! Computing the right-hand side and Gram data in the base dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Oracle

open Holant.Interpolation Matrix

variable {X I : Type} [Fintype I] {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
  {A : Type} [CommRing A] {d : ℕ} {B : Frame d A} {φ : A →+* ℂ}
  {n r : X → ℕ} {w : (x : X) → Fin (n x) → I → ℂ} {v : X → I → ℂ}

theorem Exact.moment {s t : X → I → ℂ} (hr : Unary ε ok enc r)
    (hs : ∀ i, Exact ε ok enc B φ (fun x => star (s x i)))
    (ht : ∀ i, Exact ε ok enc B φ (fun x => t x i)) :
    Exact ε ok enc B φ (fun x => (∑ i, star (s x i) * t x i) ^ r x) :=
  (Exact.sum_fixed (u := fun x i => star (s x i) * t x i) (fun i => (hs i).mul (ht i))).pow hr

theorem Exact.gram_table (hr : Unary ε ok enc r)
    (hw : ∀ i, Exact ε ok (atIndex enc n) B φ (fun y => w y.1 y.2 i))
    (hc : ∀ i, Exact ε ok (atIndex enc n) B φ (fun y => star (w y.1 y.2 i))) :
    FieldAccess ε ok enc B φ (fun x => gram (r x) (w x)) := by
  intro Y code a i j ha hi hj
  exact Exact.moment (s := fun y => w (a y) (i y)) (t := fun y => w (a y) (j y))
    (hr.read a ha)
    (fun k => (hc k).read (fun y => ⟨a y,i y⟩) (Builds.argument a i ha hi))
    (fun k => (hw k).read (fun y => ⟨a y,j y⟩) (Builds.argument a j ha hj))

theorem Exact.moment_vector (hr : Unary ε ok enc r)
    (hc : ∀ i, Exact ε ok (atIndex enc n) B φ (fun y => star (w y.1 y.2 i)))
    (hv : ∀ i, Exact ε ok enc B φ (fun x => v x i)) :
    Exact ε ok (atIndex enc n) B φ (fun y => moments (r y.1) (w y.1) (v y.1) y.2) := by
  unfold moments
  have hf (k : I) : Exact ε ok (atIndex enc n) B φ (fun y => v y.1 k) :=
    (hv k).read (fun y : Range n => y.1) (Builds.base enc n)
  exact Exact.moment (X := Range n) (I := I) (B := B) (φ := φ) (r := fun y => r y.1)
    (s := fun y => w y.1 y.2) (t := fun y => v y.1) (hr.atBase n) hc hf

theorem FieldAccess.mul_vector {M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) ℂ}
    (hn : Unary ε ok enc n) (h : FieldAccess ε ok enc B φ M)
    {u : (x : X) → Fin (n x) → ℂ}
    (hu : Exact ε ok (atIndex enc n) B φ (fun y => u y.1 y.2)) :
    Exact ε ok (atIndex enc n) B φ (fun y => (M y.1 *ᵥ u y.1) y.2) := by
  let m := fun y : Range n => n y.1
  have i := (Unary.index (ε := ε) (ok := ok) enc n).atBase m
  have j := Unary.index (ε := ε) (ok := ok) (atIndex enc n) m
  have e := (Builds.base (ε := ε) (ok := ok) enc n).atBase m
  have t := h (fun z : Range m => z.1.1) (fun z => z.1.2) Sigma.snd e i j
  have z := hu.read (fun z : Range m => ⟨z.1.1,z.2⟩)
    (Builds.argument (fun z : Range m => z.1.1) Sigma.snd e j)
  exact Exact.sum (fun y s => M y.1 y.2 s * u y.1 s) (hn.atBase n) (t.mul z)

end Holant.Oracle
