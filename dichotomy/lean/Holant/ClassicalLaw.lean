import Holant.ClassicalOrdinary
import Holant.ClassicalSupportTest
import Holant.ClassicalIncidence

/-!
# Pauli group law from one controlled incidence table

For a nonzero component of U*V in the line W, the product UW lies in
the line V. Thus equating the two products is one conjunction and one
summation on the original three-label incidence predicate. No separate
commutation test or selected identity label is required.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open ClassicalSum Channel Matrix
open scoped Classical

variable {S X : Type} [Fintype S] [Zero S] [Fintype X] [DecidableEq X] [Nonempty X]

abbrev LabelFamily (S : Type) [Fintype S] := Family (fun _ : Unit => S)
def triple (f : S → S → S → ℂ) (x : Fin 3 → S) := f (x 0) (x 1) (x 2)

namespace LabelFamily

variable (C : LabelFamily S)

def has (f : S → S → S → ℂ) := Family.toTables C |>.has (fun _ : Fin 3 => ()) (triple f)

variable {f : S → S → S → ℂ}

omit [Zero S] in
theorem rectangular (hf : has C f) :
    ClassicalSum.Rectangular {x : Fin 3 → S | triple f x ≠ 0} := by
  let φ := RingHom.id ℂ
  have h : (C.integral φ).has (fun _ : Fin 3 => ()) (triple f) := hf
  exact reduce_rectangular φ (C.rectangles φ (fun _ _ h => h) h)

omit [Zero S] in
theorem supports (hf : has C f) :
    ClassicalSum.Supported (fun p : S × S => fun u => f p.1 p.2 u ≠ 0) := by
  apply supported_of_rectangle
  rintro ⟨s,t⟩ ⟨a,b⟩ u v h1 h2 h3
  let B := {i : Fin 3 | i ≠ 2}
  have hL : Transitions.Agree B ![s,t,v] ![s,t,u] := by
    intro i hi
    change i ≠ 2 at hi
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  have hR : Transitions.Agree Bᶜ ![s,t,u] ![a,b,u] := by
    intro i hi
    have e : i = 2 := by simpa [B] using hi
    subst i; rfl
  obtain ⟨x,hx,hb,hc⟩ := rectangular C hf B ![s,t,v] h3 ![s,t,u] h1 ![a,b,u] h2 hL hR
  have e0 : x 0 = a := hb 0 (by simp [B])
  have e1 : x 1 = b := hb 1 (by simp [B])
  have e2 : x 2 = v := hc 2 (by simp [B])
  change f (x 0) (x 1) (x 2) ≠ 0 at hx
  rwa [e0,e1,e2] at hx

theorem projected (hf : has C f) :
    ClassicalSum.Supported (fun s t => (∑ u, f s t u) ≠ 0) := by
  apply supported_of_rectangle
  intro s a t b h1 h2 h3
  let g := fun s t (_ : S) => ∑ u, f s t u
  have hg : has C g := by
    have hh := C.sum (s := fun _ : Fin 3 => ()) (f := triple f) hf 2
    apply Eq.mp _ hh
    apply congrArg (C.toTables.has (fun _ : Fin 3 => ()))
    funext x
    change (∑ a : S, triple f (Function.update x 2 a)) = ∑ a, f (x 0) (x 1) a
    simp [triple]
  let B := {i : Fin 3 | i = 0}
  have hL : Transitions.Agree B ![s,b,0] ![s,t,0] := by
    intro i hi
    have e : i = 0 := hi
    subst i; rfl
  have hR : Transitions.Agree Bᶜ ![s,t,0] ![a,t,0] := by
    intro i hi
    change i ≠ 0 at hi
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  obtain ⟨x,hx,hb,hc⟩ := rectangular C hg B ![s,b,0] h3 ![s,t,0] h1 ![a,t,0] h2 hL hR
  have e0 : x 0 = a := hb 0 rfl
  have e1 : x 1 = b := hc 1 (by simp [B])
  change (∑ u, f (x 0) (x 1) u) ≠ 0 at hx
  rwa [e0,e1] at hx

omit [Zero S] in
theorem compare (hf : has C f) : has C (fun s t u => f s u t * f t u s) := by
  have h1 := C.pull (fun _ : Fin 3 => ()) ![0,2,1] (f := triple f) hf
  have h2 := C.pull (fun _ : Fin 3 => ()) ![1,2,0] (f := triple f) hf
  exact C.mul h1 h2

end LabelFamily

namespace Lines

variable (T : Lines X S)

theorem hit_iff_product (s t u : S) : T.P.Hits s u t ↔ u = T.op s t := by
  constructor
  · intro h
    have hp := T.product (T.block s)
      (T.P.localized T.positive h (T.block s) (T.block u))
    rw [← Matrix.mul_assoc,T.otherUnit,Matrix.one_mul] at hp
    exact T.P.unique (T.block u) hp (T.nz u)
  · rintro rfl
    refine ⟨_,_,T.block s,T.multiply s t,?_⟩
    rw [← Matrix.mul_assoc,T.unit,Matrix.one_mul,show T.P.proj t _ = _ from T.block t]
    exact T.nz t

theorem from_incidence (C : LabelFamily S) {f : S → S → S → ℂ} (hf : LabelFamily.has C f)
    (h : ∀ s t u, f s t u ≠ 0 ↔ T.P.Hits s t u) : T.CommutationTest := by
  obtain ⟨M,hM,hm⟩ := LabelFamily.projected C (LabelFamily.compare C hf)
  refine ⟨M,hM,?_⟩
  intro s t
  rw [hm]
  dsimp only
  rw [Finset.sum_eq_single (T.op s t)]
  · rw [mul_ne_zero_iff,h,h,T.hit_iff_product,T.hit_iff_product,eq_self,true_and]
  · intro u _ hu
    have hz := mt ((h s u t).trans (T.hit_iff_product s t u)).mp hu
    rw [not_not.mp hz,zero_mul]
  exact fun h' => (h' (Finset.mem_univ _)).elim

end Lines

namespace Splitting

variable (P : Splitting X S) (C : LabelFamily S) {f : S → S → S → ℂ}
  (hf : LabelFamily.has C f) (h : ∀ s t u, f s t u ≠ 0 ↔ P.Hits s t u)

include hf h in
omit [Nonempty X] in
theorem from_table : P.Positive := by
  obtain ⟨M,hM,hm⟩ := LabelFamily.supports C hf
  exact ⟨M,hM,fun s t u => (hm (s,t) u).trans (h s t u)⟩

include hf h in
theorem from_table_comm :
    (P.lines (P.from_table C hf h)).CommutationTest :=
  (P.lines (P.from_table C hf h)).from_incidence C hf h

def basisFromTable :
    let T := P.lines (P.from_table C hf h)
    let _ := T.group (P.from_table_comm C hf h)
    Projective X S :=
  (P.lines (P.from_table C hf h)).projective (P.from_table_comm C hf h)

def basisFromIncidence
    (hi : LabelFamily.has C (fun s t u => (P.incidence (s,t) u : ℂ))) :=
  P.basisFromTable C hi (fun s t u => Complex.ofReal_ne_zero.trans (P.incident s t u))

end Splitting

end Holant.Pauli

