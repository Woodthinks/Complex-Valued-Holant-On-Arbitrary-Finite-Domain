import Holant.ListedSystem

/-! All simultaneously achievable strict inequalities in one LP call. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Poly
open Oracle Oracle.Book

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  (s : LP.Solver) (a : Book I) (b : Book J) (m : J → Row I)

def cubePoint := (solve s m b.order (columns a b).order).choose

theorem cubePoint_eq : s.solve (system m b.order (columns a b).order) = some (cubePoint s a b m) :=
  (solve s m b.order (columns a b).order).choose_spec.1

def optimalPoint := decode (cubePoint s a b m ∘ (columns a b).order)

theorem maximal : Maximal m (lift (optimalPoint s a b m)) :=
  (solve s m b.order (columns a b).order).choose_spec.2

theorem strict (j : J) :
    0 < (cubePoint s a b m ((columns a b).order (slack j))).num.toNat ↔
      0 < eval (m j) (lift (optimalPoint s a b m)) := by
  have e := ((system_iff _).mp (s.feasible (cubePoint_eq s a b m))).1 j
  rw [augment_eq,sub_eq_zero] at e
  unfold lift optimalPoint
  rw [eval_cast,e,Rat.cast_pos]
  rw [← Rat.num_pos]
  simp only [Function.comp_apply]
  omega

theorem strict_iff (j : J) :
    0 < eval (m j) (lift (optimalPoint s a b m)) ↔
      ∃ w : I → ℝ, Feasible m w ∧ 0 < eval (m j) w := by
  have h := maximal s a b m
  exact ⟨fun p => ⟨_,h.1,p⟩,fun ⟨w,f,p⟩ => h.2 w f j p⟩

namespace Given
variable {X : Type} {enc : X → Word} {U V : X → Type}
  [∀ x, Fintype (U x)] [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
  {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)} {m : ∀ x, V x → Row (U x)}
  (h : Given enc a b m)
include h

theorem coordinate {i : ∀ x, Columns (U x) (V x)}
    (hi : Read enc (fun x => columns (a x) (b x)) i) :
    let q := fun x => cubePoint s (a x) (b x) (m x) ((columns (a x) (b x)).order (i x))
    Binary false (fun _ => True) enc (fun x => (q x).num.toNat) ∧
    Binary false (fun _ => True) enc (fun x => (q x).den) :=
  h.system_input.component s (fun x => cubePoint_eq s (a x) (b x) (m x)) _ (listed h.indices hi)

theorem strict_row {j : ∀ x, V x} (hj : Read enc b j) :
    Tests enc (fun x => 0 < eval (m x (j x)) (lift (optimalPoint s (a x) (b x) (m x)))) :=
  ((Binary.const _ 0).lt (h.coordinate s (inr a (inr a hj))).1).iff
    (fun x => strict s (a x) (b x) (m x) (j x))

include s in
theorem possible {j : ∀ x, V x} (hj : Read enc b j) :
    Tests enc (fun x => ∃ w : U x → ℝ, Feasible (m x) w ∧ 0 < eval (m x (j x)) w) :=
  (h.strict_row s hj).iff fun x => strict_iff s (a x) (b x) (m x) (j x)

end Given
end Holant.Channel.Filtration.Poly
