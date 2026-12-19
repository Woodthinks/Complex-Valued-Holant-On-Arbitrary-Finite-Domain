import Holant.ManyStar
import Holant.ManyValues
import Holant.MachineOrbitColor

/-! Following through identities on every color, with one free choice per closed orbit. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Bypass
open Oracle Orbit Cook.Directed
open scoped Classical

variable {C D : Type} (G : Net (root C) Bool)

def edge (b : C) : Equiv.Perm (Fin G.n) where
  toFun i := (G.wire b (i,())).1
  invFun i := ((G.wire b).symm (i,())).1
  left_inv i := by
    have e (x : Fin G.n × (root C).port b) : (x.1,()) = x := by rcases x with ⟨a,⟨⟩⟩; rfl
    dsimp only
    rw [e (G.wire b (i,())),Equiv.symm_apply_apply]
  right_inv i := by
    have e (x : Fin G.n × (root C).port b) : (x.1,()) = x := by rcases x with ⟨a,⟨⟩⟩; rfl
    dsimp only
    rw [e ((G.wire b).symm (i,())),Equiv.apply_symm_apply]

abbrev removed : Sheets C where
  n := size G.label
  wire c := compressed (edge G c) G.label

variable [Fintype C] [DecidableEq C]

def circles := ∑ c, Fintype.card (Free (edge G c) G.label)

abbrev Core (D : Type) := Fin (size G.label) → C → D
abbrev Extra (D : Type) := ∀ c, Free (edge G c) G.label → D

def paint (x : Core G D × Extra G D) (i : Fin G.n) : State (root C) D :=
  fun b _ => color (edge G b) G.label (fun v => x.1 (index G.label v) b,x.2 b) i

omit [Fintype C] [DecidableEq C] in
theorem paint_injective : Function.Injective (paint G (D := D)) := by
  intro x y h
  have he (c : C) : (fun v => x.1 (index G.label v) c,x.2 c) =
      (fun v => y.1 (index G.label v) c,y.2 c) :=
    color_injective (edge G c) G.label
      (funext (fun i => congrFun (congrFun (congrFun h i) c) ()))
  apply Prod.ext
  · funext i c
    obtain ⟨v,rfl⟩ := (index G.label).surjective i
    exact congrFun (Prod.mk.inj (he c)).1 v
  · exact funext fun c => (Prod.mk.inj (he c)).2

omit [Fintype C] [DecidableEq C] in
theorem paints (x : Fin G.n → State (root C) D)
    (h : ∀ i, G.label i = false → x i = G.output x i) : x ∈ Set.range (paint G) := by
  have ok (b : C) (i : Fin G.n) (e : G.label i = false) :
      x (edge G b i) b () = x i b () := by
    rw [h i e]
    rfl
  choose f hf using fun b => completion _ _ (fun i => x i b ()) (ok b)
  refine ⟨(fun j b => (f b).1 ((index G.label).symm j),fun b => (f b).2),?_⟩
  funext i k p
  cases p
  simp only [paint,Equiv.symm_apply_apply]
  exact congrFun (hf k) i

omit [Fintype C] [DecidableEq C] in
theorem paint_idle (x : Core G D × Extra G D) (i : Fin G.n) (e : G.label i = false) :
    paint G x i = G.output (paint G x) i := by
  funext k p
  cases p
  change paint G x i k () = paint G x (edge G k i) k ()
  simp only [paint,color,place_step _ _ e]

def surviving (T : Op C D) (x : Core G D) (j : Fin (size G.label)) :=
  T (x j) (fun b => x ((removed G).wire b j) b)

omit [Fintype C] [DecidableEq C] in
theorem paint_live (T : Op C D) (x : Core G D × Extra G D) (i : Kept G.label) :
    physical T (paint G x i.val) (G.output (paint G x) i.val) =
      surviving G T x.1 (index G.label i) := by
  change T (fun c => paint G x i.val c ()) (fun c => paint G x (edge G c i.val) c ()) = _
  simp [paint,color,place_next,place_kept,surviving,removed,compressed]

variable [DecidableEq D]

omit [DecidableEq C] in
theorem paint_product (T : Op C D) (x : Core G D × Extra G D) :
    (∏ i, padded T (G.label i) ((paint G) x i) (G.output ((paint G) x) i)) =
      ∏ j, surviving G T x.1 j := by
  let f := fun i => physical T ((paint G) x i) (G.output ((paint G) x) i)
  calc
    _ = ∏ i, if G.label i = true then f i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      cases h : G.label i
      · simp [padded,Matrix.one_apply,paint_idle G x i h]
      · rfl
    _ = ∏ i : Kept G.label, f i.val := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter
        (fun i => G.label i = true) ↔ G.label i = true) f
    _ = _ := Fintype.prod_equiv (index G.label) _ _ (fun i => paint_live G T x i)

variable [Fintype D]

theorem remove_value (T : Op C D) :
    G.value (padded T) = (Fintype.card D : ℂ)^(circles G) * (removed G).value T := by
  let g := fun x : Core G D × Extra G D => ∏ j, surviving G T x.1 j
  calc
    _ = ∑ x, g x := by
      symm
      refine Fintype.sum_of_injective (paint G) (paint_injective G) _ _ ?_ ?_
      · intro x h
        have e : ¬∀ i, G.label i = false → x i = G.output x i :=
          fun k => h (paints G x k)
        obtain ⟨i,hi⟩ := not_forall.mp e
        obtain ⟨b,u⟩ := not_imp.mp hi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [padded,b,u])
      · exact fun x => (paint_product G T x).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, value_formula]
      simp only [g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Extra,
        Fintype.card_pi,Nat.cast_pow,Finset.prod_const,circles,Finset.prod_pow_eq_pow_sum]
      rw [← Finset.mul_sum]
      rfl

end Holant.Many.Bypass
