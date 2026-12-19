import Holant.ManyStar
import Holant.ManyExpansion

/-! Expanding typed diagrams of a packed graph into ordinary gadgets.
A packed graph occurrence becomes one copy of the original ordered vertices.
An identity occurrence becomes one equality vertex per edge colour. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed
open scoped Classical

variable {D : Type} {F : Alphabet D} (G : Instance F)

private def Sheet : Bool → Type
  | false => Color G
  | true => Fin G.vertices

private instance (b : Bool) : Fintype (Sheet G b) := by
  cases b
  · exact inferInstanceAs (Fintype (Fin G.edges))
  · exact inferInstanceAs (Fintype (Fin G.vertices))

private def sheetLabel : (b : Bool) → Sheet G b → F.Label
  | false, _ => none
  | true, v => G.graph.label v

private def sheetPin : (b : Bool) →
    (Σ v : Sheet G b, Fin (F.degree (sheetLabel G b v))) ≃ Color G × Bool
  | false => (Equiv.sigmaEquivProd _ _).trans ((Equiv.refl _).prodCongr Diagram.loopNo.symm)
  | true => ends G

variable {B E : Bundle (Color G)} {W : Type} (J : Block (root (Color G)) B E W Bool)

private def endpoint (c : Color G) (b : Bool) : W × Unit ≃ E.port c ⊕ B.port c :=
  if b then J.exit c else J.entry c

private def routing : W × (Color G × Bool) ≃
    ((Σ c, E.port c) × Bool) ⊕ ((Σ c, B.port c) × Bool) where
  toFun p := match endpoint G J p.2.1 p.2.2 (p.1, ()) with
    | .inl e => .inl (⟨p.2.1, e⟩, p.2.2)
    | .inr q => .inr (⟨p.2.1, q⟩, p.2.2)
  invFun
    | .inl (⟨c,e⟩,b) => (((endpoint G J c b).symm (.inl e)).1, c, b)
    | .inr (⟨c,q⟩,b) => (((endpoint G J c b).symm (.inr q)).1, c, b)
  left_inv := by
    rintro ⟨w,c,b⟩
    generalize h : endpoint G J c b (w, ()) = p
    have e : (endpoint G J c b).symm p = (w, ()) := by rw [← h, Equiv.symm_apply_apply]
    cases p <;> simp [h, e]
  right_inv := by
    have h (c : Color G) (b : Bool) (p : E.port c ⊕ B.port c) :
        endpoint G J c b (((endpoint G J c b).symm p).1, ()) = p := by
      rw [← Subsingleton.elim ((endpoint G J c b).symm p).2 (), Prod.eta,
        Equiv.apply_symm_apply]
    rintro (⟨⟨c,e⟩,b⟩ | ⟨⟨c,q⟩,b⟩) <;> simp [h]

/-- Expand the packed or identity label at each site using its original incidences. -/
private def expandBlock : Wiring F.degree (Σ w, Sheet G (J.label w))
    (Σ c, E.port c) ((Σ c, B.port c) × Bool) where
  label v := sheetLabel G (J.label v.1) v.2
  pin := (Equiv.sigmaAssoc _).trans ((Equiv.sigmaCongrRight fun w =>
    sheetPin G (J.label w)).trans ((Equiv.sigmaEquivProd _ _).trans (routing G J)))

/-- Convert the two sides of an operator into an assignment on its ordered ends. -/
def blockBoundary {C : Type} {B : Bundle C} (x y : State B D) : ((Σ c, B.port c) × Bool) → D :=
  fun p => if p.2 then y p.1.1 p.1.2 else x p.1.1 p.1.2

private def asState {C : Type} {E : Bundle C} : ((Σ c, E.port c) → D) ≃ State E D where
  toFun z c p := z ⟨c,p⟩
  invFun z p := z p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem expandBlock_port (z : (Σ c, E.port c) → D) (x y : State B D)
    (w : W) (v : Sheet G (J.label w)) (i : Fin (F.degree (sheetLabel G (J.label w) v))) :
    (expandBlock G J).port z (blockBoundary x y) ⟨w,v⟩ i =
    let a := sheetPin G (J.label w) ⟨v,i⟩
    if a.2 then Block.coordinates J.exit (asState z) y w a.1 ()
           else Block.coordinates J.entry (asState z) x w a.1 () := by
  change Sum.elim (fun e => z e.1) (blockBoundary x y)
    (routing G J (w, sheetPin G (J.label w) ⟨v,i⟩)) = _
  rcases sheetPin G (J.label w) ⟨v,i⟩ with ⟨c,b⟩
  cases b
  · cases h : J.entry c (w, ()) <;> simp [routing, endpoint, h, Block.coordinates, blockBoundary, asState]
  · cases h : J.exit c (w, ()) <;> simp [routing, endpoint, h, Block.coordinates, blockBoundary, asState]

variable [Fintype D] [DecidableEq D]

private theorem sheet_value (b : Bool) (x y : State (root (Color G)) D) :
    (∏ v : Sheet G b, F.table (sheetLabel G b v) (fun i =>
      let p := sheetPin G b ⟨v,i⟩
      if p.2 then y p.1 () else x p.1 ())) = padded (network G) b x y := by
  cases b
  · change (∏ c : Color G, if x c () = y c () then (1 : ℂ) else 0) = (1 : Gate _ D) x y
    have he : (∀ c, x c () = y c ()) ↔ x = y := by
      constructor
      · intro h
        funext c p
        cases p
        exact h c
      · rintro rfl c
        rfl
    simp [Matrix.one_apply, Fintype.prod_ite_zero, he]
  · change (∏ v, F.table (G.graph.label v) _) = network G (line x) (line y)
    rw [network_entry]
    rfl

section
variable [Fintype W]

private theorem expandBlock_eval (x y : State B D) :
    (expandBlock G J).eval F.table (blockBoundary x y) = J.value (padded (network G)) x y := by
  rw [Wiring.eval, Block.value, Matrix.of_apply]
  apply Fintype.sum_equiv asState
  intro z
  rw [Wiring.term, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← sheet_value G (J.label w)]
  refine Finset.prod_congr rfl fun v _ => congrArg (F.table (sheetLabel G (J.label w) v)) ?_
  exact funext (expandBlock_port G J z x y w v)

/-- Every ordinary block on the packed input graph with four ordered ports
is the signature of an ordinary gadget over the input alphabet. -/
theorem block_four_port (q : ((Σ c, B.port c) × Bool) ≃ Port) :
    ∃ H : Gadget F, ∀ x y : State B D,
      H.eval (blockBoundary x y ∘ q.symm) = J.value (padded (network G)) x y := by
  let K : Wiring F.degree (Σ w, Sheet G (J.label w)) (Σ c, E.port c) Port :=
    ⟨(expandBlock G J).label, (expandBlock G J).pin.trans (Equiv.sumCongr (Equiv.refl _) q)⟩
  refine ⟨Diagram.ofWiring K, fun x y => ?_⟩
  rw [Diagram.eval_ofWiring, ← expandBlock_eval G J]
  refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (K.label v))
  funext i
  change Sum.elim (fun p => z p.1) (blockBoundary x y ∘ q.symm)
    (Sum.map id q ((expandBlock G J).pin ⟨v,i⟩)) =
    Sum.elim (fun p => z p.1) (blockBoundary x y) ((expandBlock G J).pin ⟨v,i⟩)
  cases (expandBlock G J).pin ⟨v,i⟩ <;> simp

end

section FourPorts

variable {C : Type} {A : Bundle C}

/-- Read a gate as a four-port tensor in the chosen boundary order. -/
def blockTable (q : ((Σ c, A.port c) × Bool) ≃ Port) (M : Gate A D) : Four D :=
  fun t => M (fun c p => t (q (⟨c,p⟩,false))) (fun c p => t (q (⟨c,p⟩,true)))

end FourPorts

variable (q : ((Σ c, B.port c) × Bool) ≃ Port) {M : Gate B D}

theorem shape_four_port (h : Shape (start (network G)) B M) :
    ∃ H : Gadget F, H.eval = blockTable q M := by
  obtain ⟨Z,inst,R,K,hK,rfl⟩ := h
  choose tags htags using hK
  let J : Block (root (Color G)) B R Z Bool := ⟨tags,K.entry,K.exit⟩
  obtain ⟨H, hH⟩ := block_four_port G J q
  refine ⟨H,funext fun t => ?_⟩
  let x : State B D := fun c p => t (q (⟨c,p⟩,false))
  let y : State B D := fun c p => t (q (⟨c,p⟩,true))
  have ht : blockBoundary x y ∘ q.symm = t := by
    funext p
    have he := q.apply_symm_apply p
    rcases h : q.symm p with ⟨⟨c,i⟩,b⟩
    rw [Function.comp_apply, h]
    rw [h] at he
    cases b <;> exact congrArg t he
  calc
    H.eval t = H.eval (blockBoundary x y ∘ q.symm) := congrArg H.eval ht.symm
    _ = J.value (padded (network G)) x y := hH x y
    _ = blockTable q (K.value id) t := by
      change J.value (padded (network G)) x y = K.value id x y
      simp only [Block.value, Matrix.of_apply, J, htags, id_eq]

/-- The ordinary four-port gadget cone contains every typed cone output of
the packed input evaluated at the same boundary. -/
theorem openCone_four_port (h : OpenCone (start (network G)) B M) :
    Interpolation.cone {T | ∃ H : Gadget F, H.eval = T} (blockTable q M) := by
  let f := fun v : State B D × State B D → ℂ => blockTable q (Interpolation.mat v)
  apply Interpolation.cone_substitution (f := f) (fun _ => Interpolation.Regular.var _)
    (fun _ _ a => ⟨a,rfl⟩) _ h
  rintro _ ⟨U,hU,rfl⟩
  exact Interpolation.subset_cone _ (shape_four_port G q hU)

end Holant.Many
