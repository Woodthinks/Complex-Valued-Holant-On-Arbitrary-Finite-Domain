import Holant.CookDirected
import Holant.MachineOrbitColor

/-!
# Directed diagrams on one gate and identities

After removing identities, the two first-return permutations give an
ordinary cover. Each bare cycle contributes a free choice in the physical
edge alphabet. This holds also when the cover has zero sheets.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Orbit
open scoped Classical

abbrev base : Bundle Bool where
  port _ := Unit

variable {D : Type}

def physical (T : (Port → D) → ℂ) : Gate base D :=
  Matrix.of fun x y => T (Cover.args (x false ()) (y false ()) (x true ()) (y true ()))

def padded [DecidableEq D] (T : (Port → D) → ℂ) (b : Bool) : Gate base D :=
  if b then physical T else 1

namespace Net

variable (G : Net base Bool)

def edge (b : Bool) : Equiv.Perm (Fin G.n) where
  toFun i := (G.wire b (i,())).1
  invFun i := ((G.wire b).symm (i,())).1
  left_inv i := by
    have e (x : Fin G.n × base.port b) : (x.1,()) = x := by rcases x with ⟨a,⟨⟩⟩; rfl
    dsimp only
    rw [e (G.wire b (i,())),Equiv.symm_apply_apply]
  right_inv i := by
    have e (x : Fin G.n × base.port b) : (x.1,()) = x := by rcases x with ⟨a,⟨⟩⟩; rfl
    dsimp only
    rw [e ((G.wire b).symm (i,())),Equiv.apply_symm_apply]

abbrev removed : Cover where
  n := size G.label
  π := compressed (G.edge false) G.label
  η := compressed (G.edge true) G.label

def circles := Fintype.card (Free (G.edge false) G.label) +
  Fintype.card (Free (G.edge true) G.label)

abbrev Core (D : Type) := (Fin (size G.label) → D) × (Fin (size G.label) → D)
abbrev Extra (D : Type) :=
  (Free (G.edge false) G.label → D) × (Free (G.edge true) G.label → D)

def paint (x : G.Core D × G.Extra D) (i : Fin G.n) : State base D :=
  fun b _ => if b then
    color (G.edge true) G.label (x.1.2 ∘ index G.label,x.2.2) i
  else color (G.edge false) G.label (x.1.1 ∘ index G.label,x.2.1) i

theorem paint_injective : Function.Injective (G.paint (D := D)) := by
  intro x y h
  have a : (x.1.1 ∘ index G.label,x.2.1) = (y.1.1 ∘ index G.label,y.2.1) :=
    color_injective (G.edge false) G.label
    (funext (fun i => congrFun (congrFun (congrFun h i) false) ()))
  have b : (x.1.2 ∘ index G.label,x.2.2) = (y.1.2 ∘ index G.label,y.2.2) :=
    color_injective (G.edge true) G.label
    (funext (fun i => congrFun (congrFun (congrFun h i) true) ()))
  apply Prod.ext
  · exact Prod.ext ((index G.label).surjective.injective_comp_right (Prod.mk.inj a).1)
      ((index G.label).surjective.injective_comp_right (Prod.mk.inj b).1)
  · exact Prod.ext (Prod.mk.inj a).2 (Prod.mk.inj b).2

theorem paints (x : Fin G.n → State base D)
    (h : ∀ i, G.label i = false → x i = G.output x i) : x ∈ Set.range G.paint := by
  have ok (b : Bool) (i : Fin G.n) (e : G.label i = false) :
      x (G.edge b i) b () = x i b () := by
    rw [h i e]
    rfl
  obtain ⟨⟨a,u⟩,ha⟩ := completion _ _ (fun i => x i false ()) (ok false)
  obtain ⟨⟨b,v⟩,hb⟩ := completion _ _ (fun i => x i true ()) (ok true)
  refine ⟨((a ∘ (index G.label).symm,b ∘ (index G.label).symm),(u,v)),?_⟩
  funext i k p
  cases p
  cases k
  · simpa [paint,Function.comp_def] using congrFun ha i
  · simpa [paint,Function.comp_def] using congrFun hb i

theorem paint_idle (x : G.Core D × G.Extra D) (i : Fin G.n) (e : G.label i = false) :
    G.paint x i = G.output (G.paint x) i := by
  funext k p
  cases p
  change G.paint x i k () = G.paint x (G.edge k i) k ()
  cases k <;> simp only [paint,color,place_step _ _ e,ite_true,ite_false,Bool.false_eq_true]

def surviving (T : (Port → D) → ℂ) (x : G.Core D) (j : Fin (size G.label)) :=
  T (Cover.args (x.1 j) (x.1 (G.removed.π j)) (x.2 j) (x.2 (G.removed.η j)))

theorem paint_live (T : (Port → D) → ℂ) (x : G.Core D × G.Extra D) (i : Kept G.label) :
    physical T (G.paint x i.val) (G.output (G.paint x) i.val) =
      G.surviving T x.1 (index G.label i) := by
  change T (Cover.args (G.paint x i.val false ()) (G.paint x (G.edge false i.val) false ())
    (G.paint x i.val true ()) (G.paint x (G.edge true i.val) true ())) = _
  simp [paint,color,place_next,place_kept,surviving,removed,compressed]

variable [DecidableEq D]

theorem paint_product (T : (Port → D) → ℂ) (x : G.Core D × G.Extra D) :
    (∏ i, padded T (G.label i) (G.paint x i) (G.output (G.paint x) i)) =
      ∏ j, G.surviving T x.1 j := by
  let f := fun i => physical T (G.paint x i) (G.output (G.paint x) i)
  calc
    _ = ∏ i, if G.label i = true then f i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      cases h : G.label i
      · simp [padded,Matrix.one_apply,G.paint_idle x i h]
      · rfl
    _ = ∏ i : Kept G.label, f i.val := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter
        (fun i => G.label i = true) ↔ G.label i = true) f
    _ = _ := Fintype.prod_equiv (index G.label) _ _ (fun i => G.paint_live T x i)

variable [Fintype D]

theorem remove_value (T : (Port → D) → ℂ) :
    G.value (padded T) = (Fintype.card D : ℂ)^G.circles * G.removed.value T := by
  let g := fun x : G.Core D × G.Extra D => ∏ j, G.surviving T x.1 j
  calc
    _ = ∑ x, g x := by
      symm
      refine Fintype.sum_of_injective G.paint G.paint_injective _ _ ?_ ?_
      · intro x h
        have e : ¬∀ i, G.label i = false → x i = G.output x i :=
          fun k => h (G.paints x k)
        obtain ⟨i,hi⟩ := not_forall.mp e
        obtain ⟨b,u⟩ := not_imp.mp hi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [padded,b,u])
      · exact fun x => (G.paint_product T x).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Cover.value]
      simp only [g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Extra,
        Fintype.card_prod,Fintype.card_fun,Nat.cast_pow,←pow_add]
      rw [← Finset.mul_sum,Fintype.sum_prod_type]
      rfl

end Net
end Holant.Cook.Directed
