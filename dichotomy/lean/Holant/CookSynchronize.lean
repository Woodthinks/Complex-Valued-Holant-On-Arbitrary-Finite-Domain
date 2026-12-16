import Holant.CookGuard

/-!
# Sector synchronization

A nonzero contribution fixes one reference colour around the cycle.
All remaining wire colours lie in that sector. Summing over the
reference colour gives exactly the dimension of the selected sector.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire.Fibre
open Holant.Cook.Directed
open scoped Classical

variable {I : Type} {B : I → Type} (G : TwoWire Bool)

abbrev Inputs (G : TwoWire Bool) (B : I → Type) :=
  (l : I) × B l × (Fin G.n × Bool → B l)

abbrev Coloring (G : TwoWire Bool) (B : I → Type) :=
  Fin G.n → State triple (Σ l, B l)

def colour (t : Inputs G B) : Coloring G B :=
  fun i _ p => ⟨t.1,match (p : Option Bool) with
    | none => t.2.1
    | some b => t.2.2 (i,b)⟩

theorem colour_inj (v : Fin G.n) : Function.Injective (colour (B := B) G) := by
  rintro ⟨l,r,a⟩ ⟨m,s,b⟩ h
  have e := congrArg (fun x : Coloring G B => x v () none) h
  obtain rfl : l = m := congrArg Sigma.fst e
  obtain rfl : r = s := by simpa [colour] using e
  obtain rfl : a = b := by
    funext ⟨i,t⟩
    simpa [colour] using congrArg (fun x : Coloring G B => x i () (some t)) h
  rfl

variable [Fintype I] [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
variable (V : ∀ l, Gate (B l))

def contribution (x : Coloring G B) :=
  ∏ i : Fin G.n, checked V (G.label i) (x i) ((attach G).output x i)

theorem value_at (l : I) (r : B l) (x : Fin G.n × Bool → B l) :
    contribution G V (colour G ⟨l,r,x⟩) =
      ∏ i, withId (V l) (G.label i) (x (i,false),x (i,true))
        (x (G.wire (i,false)),x (G.wire (i,true))) := by
  apply Finset.prod_congr rfl
  intro i _
  rw [checked_apply,ite_eq_left (by exact ⟨rfl,rfl⟩)]
  exact direct_same (fun t => withId (V t) (G.label i)) l
    (x (i,false),x (i,true)) (x (G.wire (i,false)),x (G.wire (i,true)))

theorem supported (v : Fin G.n) (x : Coloring G B) (h : contribution G V x ≠ 0) :
    x ∈ Set.range (colour G) := by
  have t (i : Fin G.n) :
      x i () none = x (finRotate G.n i) () none ∧
      (x i () (some false)).1 = (x i () none).1 ∧
      (x i () (some false)).1 = (x i () (some true)).1 := by
    have z := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
    rw [checked_apply] at z
    split at z
    · rename_i e
      refine ⟨e.1,e.2,?_⟩
      by_contra ne
      exact z (direct_ne _ ne)
    · exact False.elim (z rfl)
  have ref (i : Fin G.n) : x i () none = x v () none :=
    const_cycle _ (fun j => (t j).1) i v
  let l := (x v () none).1
  have wire (p : Fin G.n × Bool) : (x p.1 () (some p.2)).1 = l := by
    rcases p with ⟨i,_|_⟩
    · exact (t i).2.1.trans (congrArg Sigma.fst (ref i))
    · exact (t i).2.2.symm.trans ((t i).2.1.trans (congrArg Sigma.fst (ref i)))
  have lift (y : Σ i, B i) (e : y.1 = l) : ∃ a : B l, (⟨l,a⟩ : Σ i, B i) = y := by
    obtain ⟨k,a⟩ := y
    change k = l at e
    subst k
    exact ⟨a,rfl⟩
  choose a ha using fun p : Fin G.n × Bool => lift (x p.1 () (some p.2)) (wire p)
  refine ⟨⟨l,(x v () none).2,a⟩,?_⟩
  funext i _ p
  cases p with
  | none => exact (ref i).symm
  | some b => exact ha (i,b)

theorem synchronized (hn : 0 < G.n) :
    (attach G).value (checked V) =
      ∑ l, (Fintype.card (B l) : ℂ) * G.value (withId (V l)) := by
  let v : Fin G.n := ⟨0,hn⟩
  change (∑ x, contribution G V x) = _
  rw [← Fintype.sum_of_injective (colour (B := B) G) (colour_inj G v)
    (fun p => contribution G V (colour G p)) (contribution G V)
    (fun x hx => Classical.byContradiction (fun ne => hx (supported G V v x ne))) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  simp [Fintype.sum_prod_type,value_at,TwoWire.value]

end Holant.Cook.TwoWire.Fibre
