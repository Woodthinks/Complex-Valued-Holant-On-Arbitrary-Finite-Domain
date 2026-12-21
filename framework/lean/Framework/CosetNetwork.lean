import Framework.CosetPass
import Holant.Representative

/-! From local coset indicators to arbitrary contractions and ordered tests. The proof uses left translations and works for a group written additively. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace Holant.Framework.Translate


variable {A B D I V E : Type} [AddGroup D] {a : I → ℕ}

def Flat (f : (A → D) → ℂ) := ∀ x y, f x ≠ 0 → f y ≠ 0 →
  ∀ z, f (y-x+z)=f z

theorem Flat.pull {f : (A → D) → ℂ} (h : Flat f) (p : A → B) :
    Flat (fun x => f (x ∘ p)) := by
  intro x y g k z
  exact h _ _ g k (z ∘ p)

theorem Flat.conj {f : (A → D) → ℂ} (h : Flat f) : Flat (fun x => star (f x)) := by
  intro x y g k z
  exact congrArg star (h x y (star_ne_zero.mp g) (star_ne_zero.mp k) z)

theorem port_translate (G : Wiring a V E B) (l u t : E → D) (x y z : B → D) (v : V) :
    G.port (u-l+t) (y-x+z) v=G.port u y v-G.port l x v+G.port t z v := by
  funext i
  simp only [Wiring.port,Pi.sub_apply,Pi.add_apply]
  cases G.pin ⟨v,i⟩ <;> rfl

theorem network [Fintype D] [Fintype V] [Fintype E] [DecidableEq E] (G : Wiring a V E B)
    (f : (i : I) → (Fin (a i) → D) → ℂ) (h : ∀ i, Flat (f i)) :
    Flat (G.eval f) := by
  intro x y s u z
  obtain ⟨l,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero s
  obtain ⟨k,_,m⟩ := Finset.exists_ne_zero_of_sum_ne_zero u
  symm
  apply Fintype.sum_equiv (Equiv.addLeft (k-l))
  intro t
  apply Finset.prod_congr rfl
  intro v w
  change _=f _ (G.port (k-l+t) (y-x+z) v)
  rw [port_translate]
  exact (h _ _ _ (Finset.prod_ne_zero_iff.mp n v w) (Finset.prod_ne_zero_iff.mp m v w) _).symm

def motion {X : Type} (e : X ≃ (A → D)) (x y : X) : Equiv.Perm X :=
  (e.trans (Equiv.addLeft (e y-e x))).trans e.symm

theorem move {X : Type} (e : X ≃ (A → D)) (x y z : X) :
    e (motion e x y z) = e y-e x+e z := e.apply_symm_apply _

theorem sends {X : Type} (e : X ≃ (A → D)) (x y : X) : motion e x y x = y := by
  apply e.injective
  rw [move,sub_add_cancel]

theorem fixes {X : Type} (e : X ≃ (A → D)) (x y : X) (h : x=y) :
    motion e x y=1 := by
  ext z
  apply e.injective
  rw [move,h,sub_self,zero_add];rfl

variable [DecidableEq D] {T : Four D}

theorem wire_flat : Flat (fun x : Fin 2 → D => if x 0=x 1 then (1:ℂ) else 0) := by
  intro x y l m z
  simp at l m
  simp [l,m]

theorem directed (h : Flat T) (i : Directed.Site) : Flat (Directed.weight T i) := by
  rcases i with (_|_)|_
  · exact h.pull Directed.order.symm
  · exact (h.pull Directed.order.symm).conj
  · exact wire_flat

variable [Fintype D]

theorem ordinary (h : Flat T) : Directed.Ordinary T := by
  intro m n p g X Y Z _ _ _ u v w
  apply pass
  intro x y z i j k a b
  refine ⟨_,_,_,?_,sends u x i,sends v y j,sends w z k,fixes _ _ _,fixes _ _ _,fixes _ _ _⟩
  intro e f l
  let join := fun a b c => Sum.elim (u a) (Sum.elim (v b) (w c))
  have t := network g.graph (Directed.weight T) (directed h) (join x y z) (join i j k) a b (join e f l)
  have s : join (motion u x i e) (motion v y j f) (motion w z k l)=
      join i j k-join x y z+join e f l := by
    funext d
    rcases d with d | d | d
    · exact congrFun (move u x i e) d
    · exact congrFun (move v y j f) d
    · exact congrFun (move w z k l) d
  change _=g.graph.eval (Directed.weight T) (join e f l)
  rw [← t,← s];rfl

theorem passes (h : Flat T) (b : Directed.Balanced T) : Directed.PassesBase T :=
  (Directed.passes_iff_at (subset_closure ⟨fun _ => Gauge.identity,Gauge.act_identity T⟩) b).mpr
    (.inr (ordinary h))

end Holant.Framework.Translate
