import Holant.TableAccess
import Holant.MachineDivision
import Mathlib.Logic.Equiv.Fin.Basic

/-! A common denominator for a variable-size table. A single list of
entries in row-major order permits the same denominator for every pivot. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

variable {X K : Type} [Field K] {ε : Bool} {ok : Answer → Prop}
  {enc : X → Word} {n : X → ℕ} {A : Type} [CommRing A] {d : ℕ}
  {B : Frame d A} {φ : A →+* K}

theorem Exact.totalInv {f : X → K} (inj : Function.Injective φ)
    (h : Exact ε ok enc B φ f) : Exact ε ok enc B φ (fun x => (f x)⁻¹) := by
  classical
  have t := h.isZero inj
  have e := t.exactValue (.one enc B φ) h
  have z : ∀ x, (if f x = 0 then (1 : K) else f x) ≠ 0 := by
    intro x
    split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true]
  exact (t.exactValue (.zero enc B φ) (e.inv z)).cong fun x => by
    by_cases a : f x = 0 <;> simp [a]

def FieldAccess (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (B : Frame d A)
    (φ : A →+* K) (M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) K) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (a : Y → X) (i j : (y : Y) → Fin (n (a y))),
    Builds ε ok code (fun y => enc (a y)) →
    Unary ε ok code (fun y => (i y).val) → Unary ε ok code (fun y => (j y).val) →
    Exact ε ok code B φ (fun y => M (a y) (i y) (j y))

namespace FieldAccess
variable {M : (x : X) → Matrix (Fin (n x)) (Fin (n x)) K}

theorem read {Y : Type} {code : Y → Word} (h : FieldAccess ε ok enc B φ M)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    FieldAccess ε ok code B φ (fun y => M (a y)) :=
  fun b i j hb => h (fun z => a (b z)) i j (ha.read b hb)

theorem clear (hn : Unary ε ok enc n) (h : FieldAccess ε ok enc B φ M) :
    ∃ N : (x : X) → Matrix (Fin (n x)) (Fin (n x)) A, ∃ b : X → A,
    Access ε ok enc B N ∧ Element ε ok enc B b ∧ (∀ x, φ (b x) ≠ 0) ∧
    ∀ x, φ.mapMatrix (N x) = φ (b x) • M x := by
  let m := fun x => n x * n x
  let z := fun y : Range m => (finProdFinEquiv.symm y.2 : Fin (n y.1) × Fin (n y.1))
  let p := fun y : Range m => M y.1 (z y).1 (z y).2
  have i := Unary.index (ε := ε) (ok := ok) enc m
  have e := hn.atBase m
  have hp : Exact ε ok (atIndex enc m) B φ p :=
    h Sigma.fst (fun y => (z y).1) (fun y => (z y).2) (Builds.base enc m)
      (i.div e) (i.mod e)
  obtain ⟨u,b,hu,hb,h₀,hu'⟩ := Exact.clear (hn.mul hn) hp
  let N := fun x => Matrix.of fun r c : Fin (n x) => u ⟨x,finProdFinEquiv (r,c)⟩
  refine ⟨N,b,?_,hb,h₀,?_⟩
  · intro Y code a r c ha hr hc
    let f := fun y => (⟨a y,finProdFinEquiv (r y,c y)⟩ : Range m)
    exact hu.read f (Builds.argument (n := m) a (fun y => (f y).2) ha
      (hc.add ((hn.read a ha).mul hr)))
  · intro x
    ext r c
    change φ (u ⟨x,finProdFinEquiv (r,c)⟩) = φ (b x) * M x r c
    rw [hu']
    simp only [p,z,Equiv.symm_apply_apply]

end FieldAccess
end Holant.Oracle
