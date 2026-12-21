import Framework.Generation
import Framework.Hidden

/-! Contraction of three corresponding legs against four-fold equality. The result is an actual binary operation, without any assumption on the rank of the other tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace Holant.Framework.Systems
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

theorem even_actual (F : Alphabet D) (p : ∀ i, Even (F.arity i)) : EvenOnly (actual F) := by
  rintro A _ ⟨m,h⟩ g (t|⟨G,c,rfl⟩)
  · exact t
  have a (j : F.Label) : Even (F.degree j) := by
    cases j
    · exact even_two
    exact p _
  have s : Even (∑ i, F.degree (G.graph.label i)) := Finset.even_sum _ (fun i _ => a (G.graph.label i))
  rw [G.graph.handshake] at s
  obtain ⟨k,r⟩ := s
  omega

def crossed : Fin 4 ⊕ Fin 4 ≃ (Fin 3 × Bool) ⊕ Bool where
  toFun := Sum.elim ![.inr false,.inl (0,false),.inl (1,false),.inl (2,false)]
    ![.inr true,.inl (0,true),.inl (1,true),.inl (2,true)]
  invFun
    | .inr false => .inl 0
    | .inr true => .inr 0
    | .inl (i,false) => .inl i.succ
    | .inl (i,true) => .inr i.succ
  left_inv := by decide
  right_inv := by decide

def front (i : D) (x : Fin 3 → D) : Fin 4 → D := Fin.cons i x

omit [Fintype D] in
theorem equality_front (i : D) (x : Fin 3 → D) :
    Signs.equality4 D (front i x) = if x=fun _ => i then 1 else 0 := by
  have s : (∀ a b, front i x a=front i x b) ↔ x=fun _ => i := by
    constructor
    · exact fun t => funext fun a => t a.succ 0
    rintro rfl a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> rfl
  simp only [Signs.equality4,s]

theorem mixed (C : System D) (p : Signs.equality4 D ∈ C.val (Fin 4))
    {f : Table D (Fin 4)} (q : f ∈ C.val (Fin 4)) :
    Matrix.of (fun i j => f (front j (fun _ => i))) ∈ binaries C := by
  have t := glue C (C.property.rename crossed (C.property.times p q))
  change toTable _ ∈ C.val Bool
  convert t using 1
  funext x
  have e (u : Fin 3 → D) :
      product (Signs.equality4 D) f (Sum.elim (fun a : Fin 3 × Bool => u a.1) x ∘ crossed) =
        Signs.equality4 D (front (x false) u) * f (front (x true) u) := by
    refine congrArg₂ (· * ·) (congrArg (Signs.equality4 D) ?_) (congrArg f ?_)
    all_goals funext i;fin_cases i <;> rfl
  simp only [e,equality_front,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

end Holant.Framework.Systems
