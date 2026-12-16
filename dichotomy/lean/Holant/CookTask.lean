import Holant.CookIndependent
import Holant.MachineDivision
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Uniform local generation of a Boolean constraint instance

The input word and two indices suffice to evaluate the forbidden-pair
predicate in polynomial time. Both loops and oriented pairs are allowed.
The reduction works under an arbitrary promise on ambient oracles.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
variable {ε : Bool} {ok : Answer → Prop} {X Y Z : Type} {enc : X → Word}

theorem Known.app {f : X → Y → Z} {g : X → Y} (hf : Known ε ok enc f)
    (hg : Known ε ok enc g) : Known ε ok enc (fun x => f x (g x)) :=
  hf.map₂ hg (fun k y => k y)

end Holant.Oracle

namespace Holant.Cook
open Oracle

structure Task where
  n : ℕ
  m : ℕ
  positive : 0 < m
  small : m < n
  bad : Fin n → Fin n → Prop

def Task.eval (t : Task) := sets t.bad t.m

structure Explicit (ε : Bool) (ok : Answer → Prop) {X : Type} (enc : X → Word)
    (t : X → Task) : Prop where
  vertices : Unary ε ok enc (fun x => (t x).n)
  request : Unary ε ok enc (fun x => (t x).m)
  forbidden : ∀ {Y : Type} {code : Y → Word} (a : Y → X)
    (i j : (y : Y) → Fin (t (a y)).n),
    Builds ε ok code (fun y => enc (a y)) →
    Unary ε ok code (fun y => (i y).val) → Unary ε ok code (fun y => (j y).val) →
    Known ε ok code (fun y => (t (a y)).bad (i y) (j y))

namespace Tableau
variable (v : Verifier)

def palette := Fintype.card (Letter v)
theorem large : 1 < palette v := by
  apply Fintype.one_lt_card_iff.mpr
  let a : Letter v := default
  exact ⟨(true,a.2),(false,a.2),by simp⟩

variable (x : Word)

def sites := rows v x * cols v x
def vertices := sites v x * palette v

theorem sites_pos : 0 < sites v x := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

def enumerate : Fin (vertices v x) ≃ Site v x × Letter v :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm
    (Fintype.equivFin (Letter v)).symm)

def condition (i j : Site v x) (a b : Letter v) :=
  compatible v x i.1.val i.2.val j.1.val j.2.val a b

def task : Task where
  n := vertices v x
  m := sites v x
  positive := sites_pos v x
  small := by simpa only [vertices,Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (large v) (sites_pos v x)
  bad := conflict (enumerate v x) (condition v x)

private theorem eqModels {U : Type} (a b : Fintype U) (p : U → Prop) :
    @models U a p = @models U b p := by
  rw [Subsingleton.elim a b]

theorem task_count : (task v x).eval = count v x := by
  change sets (conflict (enumerate v x) (condition v x)) (sites v x) = _
  have e : sites v x = Fintype.card (Site v x) := by simp [Site,sites]
  rw [e,count_sets]
  rw [← parsimonious v x]
  exact eqModels _ _ _

variable {ε : Bool} {ok : Answer → Prop} {Y : Type} {code : Y → Word} {a : Y → Word}

theorem height (v : Verifier) : Unary ε ok id (rows v) :=
  (Unary.bound id v.time).add (.const _ 1)

theorem width (v : Verifier) : Unary ε ok id (cols v) :=
  (((Unary.length (.identity id)).add (.bound id v.length)).add
    (.bound id v.time)).add (.const _ 1)

theorem requested (v : Verifier) : Unary ε ok id (sites v) := (height v).mul (width v)
theorem total (v : Verifier) : Unary ε ok id (vertices v) :=
  (requested v).mul (.const _ (palette v))

variable {t p u q : Y → ℕ} {A B : Y → Letter v}

theorem readable (ha : Builds ε ok code a)
    (ht : Unary ε ok code t) (hp : Unary ε ok code p)
    (hu : Unary ε ok code u) (hq : Unary ε ok code q)
    (hA : Known ε ok code A) (hB : Known ε ok code B) :
    Known ε ok code (fun y => compatible v (a y) (t y) (p y) (u y) (q y) (A y) (B y)) := by
  have len : Unary ε ok code (fun y => v.length.eval (a y).length) :=
    ha.compose (.unary_clock _ v.length true)
  have time : Unary ε ok code (fun y => v.time.eval (a y).length) :=
    ha.compose (.unary_clock _ v.time true)
  have cap := ((Unary.length ha).add len).add time
  have x₁ := (((hA.map (Test v)).app hB).app (ha.get hp)).app ht.zero
  have x₂ := (((x₁.app (hp.lt len)).app (ht.eq time)).app hp.zero).app (hp.eq cap)
  have x₃ := ((x₂.app (ht.eq hu)).app hq.zero).app (hq.eq (hp.sub (.const _ 1)))
  exact ((x₃.app (hq.eq (hp.add (.const _ 1)))).app (hu.eq (ht.add (.const _ 1)))).app (hp.eq hq)

theorem explicit : Explicit ε ok id (task v) := by
  refine ⟨total v,requested v,?_⟩
  intro Y code a i j ha hi hj
  let : NeZero (palette v) := ⟨by have := large v; omega⟩
  let w : Y → ℕ := fun y => cols v (a y)
  have hw : Unary ε ok code w := ha.compose ((width v).pullback a)
  have hix := hi.div (.const _ (palette v))
  have hjx := hj.div (.const _ (palette v))
  have hiL : Known ε ok code (fun y => (enumerate v (a y) (i y)).2) := by
    apply Known.map (f := fun y => (finProdFinEquiv.symm
      (show Fin (sites v (a y) * palette v) from i y)).2) _ (Fintype.equivFin (Letter v)).symm
    exact Unary.asFin (hi.mod (.const _ _))
  have hjL : Known ε ok code (fun y => (enumerate v (a y) (j y)).2) := by
    apply Known.map (f := fun y => (finProdFinEquiv.symm
      (show Fin (sites v (a y) * palette v) from j y)).2) _ (Fintype.equivFin (Letter v)).symm
    exact Unary.asFin (hj.mod (.const _ _))
  have h := readable v ha (hix.div hw) (hix.mod hw) (hjx.div hw) (hjx.mod hw) hiL hjL
  have hs : Known ε ok code
      (fun y => (enumerate v (a y) (i y)).1 = (enumerate v (a y) (j y)).1) := by
    apply (((hix.div hw).eq (hjx.div hw)).and ((hix.mod hw).eq (hjx.mod hw))).iff
    intro y
    rw [Prod.ext_iff,Fin.ext_iff,Fin.ext_iff]
    rfl
  exact (hs.and (hiL.eq hjL).not).or h.not

end Tableau
end Holant.Cook
