import Holant.ManyFourPort

/-! A block over the two-loop bouquet, with adjoints, is an ordinary
typed diagram with one boundary position for each physical incidence. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Cook.Directed Matrix

inductive Label
  | tensor (adjoint : Bool)
  | identity

def gate {D : Type} [DecidableEq D] (T : Four D) : Label → Gate base D
  | .tensor false => Cook.Directed.physical T
  | .tensor true => (Cook.Directed.physical T)ᴴ
  | .identity => 1

def starters {D : Type} [DecidableEq D] (T : Four D) := Set.range (gate T)

private def Vertex : Label → Type
  | .tensor _ => Unit
  | .identity => Bool

private instance (l : Label) : Fintype (Vertex l) := by
  cases l
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Bool)

private def site : (l : Label) → Vertex l → Directed.Site
  | .tensor b, _ => .tensor b
  | .identity, c => .wire c

private def reverseEnd : Equiv.Perm Port :=
  ⟨Directed.opposite,Directed.opposite,fun p => Prod.ext rfl (Bool.not_not p.2),
    fun p => Prod.ext rfl (Bool.not_not p.2)⟩

private def sheetPorts :
    (l : Label) → (Σ v : Vertex l, Fin (Directed.arity (site l v))) ≃ Port
  | .tensor b =>
      (Equiv.sigmaEquivProd _ _).trans ((Equiv.uniqueProd (Fin 4) Unit).trans
        (Directed.order.trans (if b then reverseEnd else Equiv.refl _)))
  | .identity =>
      (Equiv.sigmaEquivProd _ _).trans ((Equiv.refl _).prodCongr Diagram.loopNo.symm)

private theorem sheetPorts_color (l : Label) (v : Vertex l) (p : Fin (Directed.arity (site l v))) :
    sheetPorts l ⟨v,p⟩ = Directed.color (site l v) p := by
  cases l with
  | tensor b =>
    cases v
    cases b <;> rfl
  | identity => rfl

variable {B E : Bundle Bool} {W : Type} (J : Block base B E W Label)

private def endpoint (c b : Bool) : W × Unit ≃ E.port c ⊕ B.port c :=
  if b then J.exit c else J.entry c

private def route : W × Port ≃ ((Σ c, E.port c) × Bool) ⊕ ((Σ c, B.port c) × Bool) where
  toFun p := match endpoint J p.2.1 p.2.2 (p.1,()) with
    | .inl e => .inl (⟨p.2.1,e⟩,p.2.2)
    | .inr q => .inr (⟨p.2.1,q⟩,p.2.2)
  invFun
    | .inl (⟨c,e⟩,b) => (((endpoint J c b).symm (.inl e)).1,c,b)
    | .inr (⟨c,q⟩,b) => (((endpoint J c b).symm (.inr q)).1,c,b)
  left_inv := by
    rintro ⟨w,c,b⟩
    generalize h : endpoint J c b (w,()) = p
    have e : (endpoint J c b).symm p = (w,()) := by rw [← h,Equiv.symm_apply_apply]
    cases p <;> simp [h,e]
  right_inv := by
    have h (c b : Bool) (p : E.port c ⊕ B.port c) :
        endpoint J c b (((endpoint J c b).symm p).1,()) = p := by
      rw [← Subsingleton.elim ((endpoint J c b).symm p).2 (),Prod.eta,Equiv.apply_symm_apply]
    rintro (⟨⟨c,e⟩,b⟩|⟨⟨c,q⟩,b⟩) <;> simp [h]

def vertices := Σ w, Vertex (J.label w)

instance [Fintype W] : Fintype (vertices J) := inferInstanceAs (Fintype (Σ w, Vertex (J.label w)))

def expanded : Wiring Directed.arity (vertices J) (Σ c, E.port c) ((Σ c, B.port c) × Bool) where
  label v := site (J.label v.1) v.2
  pin := (Equiv.sigmaAssoc _).trans ((Equiv.sigmaCongrRight fun w =>
    sheetPorts (J.label w)).trans ((Equiv.sigmaEquivProd _ _).trans (route J)))

theorem expanded_color (j : Σ v, Fin (Directed.arity ((expanded J).label v)))
    (e : Σ c, E.port c) (b : Bool) (h : (expanded J).pin j = .inl (e,b)) :
    Directed.color ((expanded J).label j.1) j.2 = (e.1,b) := by
  rcases j with ⟨⟨w,v⟩,p⟩
  have he := congrArg (route J).symm h
  change (route J).symm (route J (w,sheetPorts _ ⟨v,p⟩)) = (route J).symm (.inl (e,b)) at he
  rw [Equiv.symm_apply_apply] at he
  exact (sheetPorts_color (J.label w) v p).symm.trans (congrArg Prod.snd he)

theorem expanded_color_open (j : Σ v, Fin (Directed.arity ((expanded J).label v)))
    (q : Σ c, B.port c) (b : Bool) (h : (expanded J).pin j = .inr (q,b)) :
    Directed.color ((expanded J).label j.1) j.2 = (q.1,b) := by
  rcases j with ⟨⟨w,v⟩,p⟩
  have he := congrArg (route J).symm h
  change (route J).symm (route J (w,sheetPorts _ ⟨v,p⟩)) = (route J).symm (.inr (q,b)) at he
  rw [Equiv.symm_apply_apply] at he
  exact (sheetPorts_color (J.label w) v p).symm.trans (congrArg Prod.snd he)

theorem expanded_primal (h : ∀ w, J.label w ≠ .tensor true) (v : vertices J) :
    (expanded J).label v ≠ .tensor true := by
  rcases v with ⟨w,v⟩
  change site (J.label w) v ≠ .tensor true
  have hw := h w
  generalize J.label w = l at v hw ⊢
  cases l with
  | tensor b => cases b <;> simp_all [site]
  | identity => simp [site]

private def asState {D : Type} {E : Bundle Bool} : ((Σ c, E.port c) → D) ≃ State E D where
  toFun z c p := z ⟨c,p⟩
  invFun z p := z p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem expanded_port {D : Type} (z : (Σ c, E.port c) → D) (x y : State B D)
    (w : W) (v : Vertex (J.label w)) (i : Fin (Directed.arity (site (J.label w) v))) :
    (expanded J).port z (Many.blockBoundary x y) ⟨w,v⟩ i =
      let a := sheetPorts (J.label w) ⟨v,i⟩
      if a.2 then Block.coordinates J.exit (asState z) y w a.1 ()
      else Block.coordinates J.entry (asState z) x w a.1 () := by
  change Sum.elim (fun e => z e.1) (Many.blockBoundary x y)
    (route J (w,sheetPorts (J.label w) ⟨v,i⟩)) = _
  rcases sheetPorts (J.label w) ⟨v,i⟩ with ⟨c,b⟩
  cases b
  · cases h : J.entry c (w,()) <;> simp [route,endpoint,h,Block.coordinates,Many.blockBoundary,asState]
  · cases h : J.exit c (w,()) <;> simp [route,endpoint,h,Block.coordinates,Many.blockBoundary,asState]

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] in
private theorem sheet_value (T : Four D) (l : Label) (x y : State base D) :
    (∏ v : Vertex l, Directed.weight T (site l v) (fun i =>
      let p := sheetPorts l ⟨v,i⟩
      if p.2 then y p.1 () else x p.1 ())) = gate T l x y := by
  cases l with
  | identity =>
    change (∏ c : Bool, if x c () = y c () then (1 : ℂ) else 0) = (1 : Gate _ D) x y
    have he : (∀ c, x c () = y c ()) ↔ x = y := by
      constructor
      · intro h
        funext c p
        cases p
        exact h c
      · rintro rfl c
        rfl
    have hxy : x false () = y false () ∧ x true () = y true () ↔ x = y := by
      simpa only [Bool.forall_bool] using he
    simp only [Fintype.prod_bool,Matrix.one_apply,ite_mul,one_mul,zero_mul]
    by_cases h₀ : x false () = y false () <;> by_cases h₁ : x true () = y true () <;>
      simp [← hxy,h₀,h₁]
  | tensor b =>
    let : Unique (Vertex (.tensor b)) := inferInstanceAs (Unique Unit)
    rw [Fintype.prod_unique]
    cases b
    · apply congrArg T
      funext p
      rcases p with ⟨_|_,_|_⟩ <;> rfl
    · apply congrArg (fun u => star (T u))
      funext p
      rcases p with ⟨_|_,_|_⟩ <;> rfl

theorem expanded_eval [Fintype W] (T : Four D) (x y : State B D) :
    (expanded J).eval (Directed.weight T) (Many.blockBoundary x y) = J.value (gate T) x y := by
  classical
  rw [Wiring.eval,Block.value,Matrix.of_apply]
  apply Fintype.sum_equiv asState
  intro z
  rw [Wiring.term]
  change (∏ v : Σ w, Vertex (J.label w),
    Directed.weight T (site (J.label v.1) v.2) ((expanded J).port z (Many.blockBoundary x y) v)) = _
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← sheet_value T (J.label w)]
  refine Finset.prod_congr rfl fun v _ => congrArg (Directed.weight T (site (J.label w) v)) ?_
  exact funext (expanded_port J z x y w v)

/-- With any partition and enumeration of its free positions, a block is
one of the ordinary three-bundle tests. -/
theorem expanded_test [Fintype W] {a b c : ℕ}
    (q : ((Σ c, B.port c) × Bool) ≃ Directed.Ends a b c) :
    ∃ K : Directed.Test a b c, ∀ (T : Four D) (x : Directed.Ends a b c → D),
      K.graph.eval (Directed.weight T) x = J.value (gate T)
        (fun c p => x (q (⟨c,p⟩,false))) (fun c p => x (q (⟨c,p⟩,true))) := by
  classical
  let G : Wiring Directed.arity (vertices J) (Σ c, E.port c) (Directed.Ends a b c) :=
    ⟨(expanded J).label,(expanded J).pin.trans (Equiv.sumCongr (Equiv.refl _) q)⟩
  let v := (Fintype.equivFin (vertices J)).symm
  let e := Fintype.equivFin (Σ c, E.port c)
  let R := G.rename v e
  have hc (i : Fin (Fintype.card (Σ c, E.port c))) (s : Bool) :
      let p := R.pin.symm (.inl (i,s))
      Directed.color (R.label p.1) p.2 = ((e.symm i).1,s) := by
    let p := R.pin.symm (.inl (i,s))
    let j := (Equiv.sigmaCongrLeft (β := fun z => Fin (Directed.arity (G.label z))) v) p
    let f := Equiv.sumCongr (e.prodCongr (Equiv.refl Bool)) q
    have he := R.pin.apply_symm_apply (.inl (i,s))
    change Sum.map (Prod.map e id) id (Sum.map id q ((expanded J).pin j)) = .inl (i,s) at he
    have he' : f ((expanded J).pin j) = .inl (i,s) := by
      rw [show f ((expanded J).pin j) =
        Sum.map (Prod.map e id) id (Sum.map id q ((expanded J).pin j)) by
          cases (expanded J).pin j <;> rfl]
      exact he
    have h := congrArg f.symm he'
    rw [Equiv.symm_apply_apply] at h
    exact expanded_color J j (e.symm i) s h
  refine ⟨⟨_,_,R,fun i => ?_⟩, fun T x => ?_⟩
  · dsimp only
    rw [hc i false,hc i true]
    rfl
  · rw [show R.eval (Directed.weight T) x = G.eval (Directed.weight T) x from
      G.eval_rename (Directed.weight T) v e x]
    rw [← expanded_eval J]
    have h (z : (Σ c, E.port c) → D) (i : vertices J)
        (j : Fin (Directed.arity (G.label i))) :
        G.port z x i j =
          (expanded J).port z (Many.blockBoundary
            (fun c p => x (q (⟨c,p⟩,false))) (fun c p => x (q (⟨c,p⟩,true)))) i j := by
      change Sum.elim (fun p => z p.1) x (Sum.map id q ((expanded J).pin ⟨i,j⟩)) =
        Sum.elim (fun p => z p.1) (Many.blockBoundary
          (fun c p => x (q (⟨c,p⟩,false))) (fun c p => x (q (⟨c,p⟩,true)))) ((expanded J).pin ⟨i,j⟩)
      rcases (expanded J).pin ⟨i,j⟩ with p | ⟨p,_|_⟩ <;> rfl
    exact Finset.sum_congr rfl fun z _ =>
      Finset.prod_congr rfl fun i _ => congrArg (Directed.weight T (G.label i)) (funext (h z i))

end Holant.Bouquet
