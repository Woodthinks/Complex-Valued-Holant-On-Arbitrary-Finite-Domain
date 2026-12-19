import Holant.MachineWeylSystem
import Holant.MachineMatRead

/-!
# Computing a generalized Pauli chart

A regular finite search returns a bicharacter and mutually inverse
coordinates. Feasibility over the larger field is enough if its
degree is a multiple of the uniform bound for the system.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic

variable {D I k G B : Type} [Fintype I] [Fintype D] [Fintype G] [Fintype B]
  [AddCommGroup G] [AddCommGroup B] [DecidableEq G] [DecidableEq D]

def HasChart (G B : Type) [Fintype G] [AddCommGroup G] [AddCommGroup B] [DecidableEq G]
    [Field k] (Q : I → Matrix (D × D) (D × D) k) :=
  ∃ (U : Matrix D G k) (V : Matrix G D k) (P : Characters G B k), Coordinates Q U V P

theorem valid [Field k] {Q : I → Matrix (D × D) (D × D) k} (hb : (Fintype.card B : k) ≠ 0) :
    HasChart G B Q ↔ ∃ v, (equations D I G B).Holds (data Q) v := by
  constructor
  · rintro ⟨U,V,P,h⟩
    exact ⟨_,witness h⟩
  · rintro ⟨w,h⟩
    obtain ⟨P,_,g⟩ := obtain_chart hb h
    exact ⟨_,_,P,g⟩

variable {X : Type} {K L Ω : X → Type} {enc : X → Word}
  [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  {e : Index K} {f : Index L} {n : ℕ}

theorem feasible (g : e.RingOps false (fun _ => True) enc)
    {Q : ∀ x, I → Matrix (D × D) (D × D) (K x)}
    (h : ∀ i, MatRead enc e (fun x => Q x i)) (hb : ∀ x, (Fintype.card B : K x) ≠ 0) :
    Tests enc (fun x => HasChart G B (Q x)) := by
  classical
  have eq : Read enc e (fun x => data (Q x)) := fun t => h t.1 t.2.1 t.2.2
  exact ((equations D I G B).feasible g eq).iff (fun x => (valid (hb x)).symm)

set_option maxHeartbeats 600000 in
theorem select (d : (equations D I G B).Sufficient K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    (hb : ∀ x, (Fintype.card B : L x) ≠ 0)
    {Q : ∀ x, I → Matrix (D × D) (D × D) (K x)}
    (hq : ∀ i, MatRead enc e (fun x => Q x i))
    (h : ∀ x, HasChart G B (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ (U : ∀ x, Matrix D G (L x)) (V : ∀ x, Matrix G D (L x))
        (P : ∀ x, Characters G B (L x)),
      MatRead enc f U ∧ MatRead enc f V ∧
      (∀ b a, f.Item false (fun _ => True) enc (fun x => (P x).val b a)) ∧
      ∀ x, Coordinates (fun i => (Q x i).map (algebraMap (K x) (L x))) (U x) (V x) (P x) := by
  classical
  have eq : Read enc e (fun x => data (Q x)) := fun t => hq t.1 t.2.1 t.2.2
  have solvable (x) : ∃ w, (equations D I G B).Holds
      (algebraMap (K x) (Ω x) ∘ data (Q x)) w := by
    obtain ⟨U,V,P,hp⟩ := h x
    rw [show algebraMap (K x) (Ω x) ∘ data (Q x) =
      data (fun i => (Q x i).map (algebraMap (K x) (Ω x))) from rfl]
    exact ⟨pack U V P.val,witness hp⟩
  obtain ⟨w,hw,v⟩ := d.select g hd eq solvable
  have c (x) := obtain_chart (Q := fun i => (Q x i).map (algebraMap (K x) (L x)))
    (w := w x) (hb x)
      (by rw [show data (fun i => (Q x i).map (algebraMap (K x) (L x))) =
        algebraMap (K x) (L x) ∘ data (Q x) from rfl]; exact v x)
  choose P hp z using c
  exact ⟨fun x => left (w x),fun x => right (w x),P,
    fun i j => hw (.inl (i,j)),fun i j => hw (.inr (.inl (i,j))),
    fun b a => (hw (.inr (.inr (b,a)))).cong (fun x => by rw [hp]; rfl),z⟩

end Holant.Oracle.Chart.Weyl
