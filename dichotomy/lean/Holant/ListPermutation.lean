import Holant.ListFirst

/-! Permutations and subsets of bounded sets. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open scoped Classical
variable {A : Type} (a : Book A)

def perms : Book (Equiv.Perm A) :=
  ((functions a (fun _ => a)).subset Function.Bijective).transport
    { toFun := fun f => Equiv.ofBijective _ f.property
      invFun := fun e => ⟨e,e.bijective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }

def sets [Fintype A] : Book (Finset A) :=
  (functions a (fun _ => fixed Bool)).transport
    { toFun := fun f => Finset.univ.filter fun i => f i
      invFun := fun s i => decide (i ∈ s)
      left_inv := by intro f; funext i; simp
      right_inv := by intro s; ext; simp }

def menus [Fintype A] := functions a (fun _ => a.sets)

variable {X : Type} {enc : X → Word} {U : X → Type} {d : ∀ x, Book (U x)}
  {p : ∀ x, Equiv.Perm (U x)} {t : ∀ x, U x} {N : ℕ}

theorem image (h : Listable enc d) (hp : Read enc (fun x => (d x).perms) p)
    (ht : Read enc d t) : Read enc d (fun x => p x (t x)) :=
  lookup h (b := fun x _ => d x) (v := fun x i => p x i) hp ht

theorem list_perms [∀ x, Fintype (U x)] (h : Listable enc d) (hn : ∀ x, (d x).entries.length ≤ N) :
    Listable enc (fun x => (d x).perms) := by
  apply list_transport
  apply list_subset (list_functions h hn (fun r _ hr _ => h.read r hr))
  intro Y c r f hr hf
  have l := h.read r hr
  let g := fun (y : Y) (i j : U (r y)) => f y i = f y j → i = j
  apply (Book.all l (f := fun y i => ∀ j, g y i j) ?_).iff
  · exact fun y => ⟨fun e => Finite.injective_iff_bijective.mp fun {_ _} => e _ _,
      fun e _ _ => @e.1 _ _⟩
  intro Z u s i hs hi
  have b := l.read s hs
  have vi := lookup b (hf.read s hs) hi
  apply Book.all b (f := fun z => g (s z) (i z))
  intro W w q j hq hj
  have vj := lookup (b.read q hq) (hf.read (s ∘ q) (hs.read q hq)) hj
  exact (eq (vi.read q hq) vj).imp (eq (hi.read q hq) hj)

variable [∀ x, Fintype (U x)]
theorem list_sets (h : Listable enc d) (hn : ∀ x, (d x).entries.length ≤ N) :
    Listable enc (fun x => (d x).sets) :=
  list_transport (list_functions h hn (fun _ _ _ _ => list_fixed Bool _)) _

theorem list_menus (h : Listable enc d) (hn : ∀ x, (d x).entries.length ≤ N) :
    Listable enc (fun x => (d x).menus) :=
  list_functions h hn (fun r _ hr _ => (list_sets h hn).read r hr)

theorem member (h : Listable enc d) {s : ∀ x, Finset (U x)}
    (hs : Read enc (fun x => (d x).sets) s) (ht : Read enc d t) :
    Tests enc (fun x => t x ∈ s x) := by
  have k := lookup h (b := fun _ _ => fixed Bool)
    (v := fun x i => decide (i ∈ s x)) hs ht
  exact ((known k).map (· = true)).iff fun _ => decide_eq_true_iff

end Holant.Oracle.Book
