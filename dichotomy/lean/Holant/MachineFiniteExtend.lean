import Holant.MachineFiniteWindow

/-!
# Choosing charts at the true dimension and exposing a common cap

The upper bound for the character group must constrain its order
to that of the physical space. Only after the search can the size
parameter be replaced by a common bound over all the wires.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl

variable {d m : ℕ} {X : Type} {enc : X → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Index K}

def Catalogue.enlarge (c : Catalogue m) (h : m ≤ d) : Catalogue d :=
  ⟨⟨c.1.val,lt_of_lt_of_le c.1.isLt (Nat.succ_le_succ h)⟩,c.2⟩

namespace Table

def extend {D k : Type} [Field k] (u : Table m D k) (h : m ≤ d) : Table d D k :=
  ⟨(u.tag.1.enlarge h,u.tag.2.enlarge h),u.U,u.V,u.P⟩

theorem Window.extend {D : X → Type} [∀ x, Fintype (D x)] {u : ∀ x, Table m (D x) (K x)}
    (s : Window enc e u) (h : m ≤ d) : Window enc e (D := D) (fun x => (u x).extend h) where
  tag := s.tag.map (fun z => (z.1.enlarge h,z.2.enlarge h))
  width := s.width
  matrix := s.matrix
  letter := s.letter

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D]
  {L Ω : X → Type} [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
  [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)] {f : Index L} {n : ℕ}

theorem exact_size (hl : Fintype.card D ≤ d)
    (bound : ∀ s : Choice (Fintype.card D), (systems D I s).Sufficient K Ω n)
    (g : Extension.Indexed enc e f) (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {p : X → ℕ} [∀ x, CharP (L x) (p x)] (hp : ∀ x, d < p x)
    {Q : ∀ x, I → Matrix (D × D) (D × D) (K x)}
    (hq : ∀ i, MatRead enc e (fun x => Q x i))
    (h : ∀ x, Applicable (Fintype.card D) (fun i => (Q x i).map (algebraMap (K x) (Ω x)))) :
    ∃ u : ∀ x, Table d D (L x), Window enc f (D := fun _ => D) u ∧
      ∀ x, Fintype.card (u x).tag.2.T ≤ Fintype.card D ∧
        (u x).Fits (fun i => (Q x i).map (algebraMap (K x) (L x))) := by
  obtain ⟨u,hu,ok⟩ := build Fintype.card_pos bound g hd (p := p)
    (fun x => hl.trans_lt (hp x)) hq h
  exact ⟨fun x => (u x).extend hl,hu.window.extend hl,
    fun x => ⟨(u x).tag.2.bound,ok x⟩⟩

end Table
end Holant.Oracle.Chart.Weyl
