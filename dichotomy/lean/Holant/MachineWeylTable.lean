import Holant.MachineWeylChoice
import Holant.MachineOptionRead
import Mathlib.Algebra.CharP.Basic

/-!
# Polynomial access to the selected Weyl tables

Each entry consists of an additive-table tag and one of the matrix
or character coordinates. The table is available for arbitrary
subsequent machine inputs, including the two orientations of a wire.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl

open Matrix Quadratic
variable {X D I : Type} [Fintype D] [DecidableEq D] [Fintype I] {d n : ℕ}

structure Table (d : ℕ) (D k : Type) [Field k] where
  tag : Choice d
  U : Matrix D tag.1.T k
  V : Matrix tag.1.T D k
  P : Characters tag.1.T tag.2.T k

namespace Table
variable {k : Type} [Field k]

def stores (u : Table d D k) : Choices D u.tag → k := pack u.U u.V u.P.val

def Fits (u : Table d D k) (Q : I → Matrix (D × D) (D × D) k) :=
  Coordinates Q u.U u.V u.P

theorem decode {Q : I → Matrix (D × D) (D × D) k}
    {s : Choice d} {w : Choices D s → k}
    (hb : (Fintype.card s.2.T : k) ≠ 0)
    (h : (systems D I s).Holds (data Q) w) :
    ∃ P : Characters s.1.T s.2.T k,
      (Table.mk s (left w) (right w) P).Fits Q ∧
      (Table.mk s (left w) (right w) P).stores = w := by
  obtain ⟨P,hp,t⟩ := obtain_chart hb h
  refine ⟨P,t,?_⟩
  funext i
  rcases i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · rfl
  · rfl
  · exact congrFun (congrFun hp a) b

variable {K L Ω : X → Type} {enc : X → Word}
  [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  {e : Index K} {f : Index L}

structure Readable (enc : X → Word) (f : Index L) (u : ∀ x, Table d D (L x)) : Prop where
  kind : Known false (fun _ => True) enc (fun x => (u x).tag)
  entries : System.Visible enc f (fun x => (u x).tag) (fun x => (u x).stores)

theorem build (pos : 0 < d) (bound : ∀ s : Choice d, (systems D I s).Sufficient K Ω n)
    (g : Extension.Indexed enc e f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {p : X → ℕ} [∀ x, CharP (L x) (p x)] (hp : ∀ x, d < p x)
    {Q : ∀ x, I → Matrix (D × D) (D × D) (K x)}
    (hq : ∀ i, MatRead enc e (fun x => Q x i))
    (h : ∀ x, Applicable d (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ u : ∀ x, Table d D (L x), Readable enc f u ∧
      ∀ x, (u x).Fits (fun i => (Q x i).map (algebraMap (K x) (L x))) := by
  obtain ⟨s,w,hs,hw,z⟩ := find pos bound g hd hq h
  have b (x) : (Fintype.card (s x).2.T : L x) ≠ 0 := by
    intro he
    have q := Nat.le_of_dvd (Fintype.card_pos (α := (s x).2.T))
      ((CharP.cast_eq_zero_iff (L x) (p x) _).mp he)
    exact (hp x).not_ge (q.trans (s x).2.bound)
  have a (x) := decode (Q := fun i => (Q x i).map (algebraMap (K x) (L x)))
    (w := w x) (b x) (by
      rw [show data (fun i => (Q x i).map (algebraMap (K x) (L x))) =
        algebraMap (K x) (L x) ∘ data (Q x) from rfl]
      exact z x)
  choose P hP r using a
  let u := fun x => Table.mk (s x) (left (w x)) (right (w x)) (P x)
  refine ⟨u,⟨hs,?_⟩,hP⟩
  change System.Visible enc f s (fun x => (u x).stores)
  rwa [show (fun x => (u x).stores) = w from funext r]

end Table
end Holant.Oracle.Chart.Weyl
