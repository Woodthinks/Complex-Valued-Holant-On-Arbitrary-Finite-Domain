import Holant.ListedMinimum
import Holant.ListedAverage

/-! Selecting an axis with sorted heights by rational minimization. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Trial
open Oracle Oracle.Book
open scoped Classical

variable {A : Type} {m : ℕ} (a : Book A) (g : A → Fin m → ℚ)

abbrev Menu (U : Type) (n : ℕ) := U × (Fin n → Finset (Fin n))

def averages (z : Menu A m) (i : Fin m) : ℚ := (∑ k ∈ z.2 i, g z.1 k) / ↑(z.2 i).card

def valid (z : Menu A m) := Patch.Eligible (averages g z)
def loss (z : Menu A m) := Patch.bill (g z.1) (averages g z)

theorem possible (b : A) : ∃ z, valid g z := by
  refine ⟨(b,fun _ => ∅),?_⟩
  simp [valid,Patch.Eligible,averages,Monotone]

def choice (b : A) : Menu A m :=
  (prod a (fin m).menus).minimize (valid g) (loss g) (possible g b)

theorem choice_spec (b : A) : MinimalAt (valid g) (loss g) (choice a g b) :=
  (prod a (fin m).menus).minimize_spec _ _ _

variable {X : Type} {enc : X → Word} {U : X → Type} {d : ∀ x, Book (U x)}
  {n : X → ℕ} {f : ∀ x, U x → Fin (n x) → ℚ}

theorem choose (l : Listable enc d) (hn : Counts enc n) {N : ℕ} (hN : ∀ x, n x ≤ N)
    (b : ∀ x, U x)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => d (r y)) i →
      RTable code (fun y => n (r y)) (fun y => f (r y) (i y))) :
    let z := fun x => choice (d x) (f x) (b x)
    Read enc d (fun x => (z x).1) ∧ RTable enc n (fun x => averages (f x) (z x)) := by
  intro z
  have ll := list_prod l (list_menus (list_fin hn) (N := N)
    (fun x => by simpa [fin,ofEquiv] using hN x))
  have v : Read enc (fun x => prod (d x) (fin (n x)).menus) z := by
    apply minimum ll
    intro Y c r p hr hp
    have t := hf r (fun y => (p y).1) hr (Book.left hp)
    have w := t.average (Book.right hp)
    exact ⟨w.eligible,w.cost t⟩
  exact ⟨Book.left v,(hf id _ (Builds.identity _) (Book.left v)).average (Book.right v)⟩

end Holant.Channel.Filtration.Trial
