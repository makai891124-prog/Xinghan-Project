import Polar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} {G : Hypermap D} {b : D → Bool}


/-- Move around a face, or cross an edge on which one side is marked. -/
def gate (G : Hypermap D) (b : D → Bool) (x y : D) : Prop :=
  G.face x = y ∨ G.edge x = y ∧ (b x = true ∨ b y = true)

def Spans (G : Hypermap D) (b : D → Bool) : Prop :=
  ∀ x, connect (gate G b) x (G.edge x)

lemma gate_base {x y : D} (h : gate G b x y) : G.glink x y :=
  h.elim (fun he => Or.inr (Or.inr he)) (fun he => Or.inl he.1)

lemma gate_face (b : D → Bool) {x y : D} (h : G.cface x y) : connect (gate G b) x y :=
  connect_mono (fun _ _ e => Or.inl e) h

variable [Fintype D]

lemma gate_sym (h : G.Plain) (b : D → Bool) : ConnectSym (gate G b) := by
  apply connectSym_of_rev
  rintro x _ (rfl|⟨rfl,hx⟩)
  · exact gate_face b (G.cfaceC.mp (fconnect1 G.face x))
  · exact connect_of_rel (Or.inr ⟨G.plain_eq h x,hx.symm⟩)

def anchor (G : Hypermap D) (x : D) : D :=
  surjInv (block_surj G.glink) (block G.glink x)

def reached (G : Hypermap D) (b : D → Bool) (x : D) : Prop :=
  connect (gate G b) (anchor G x) x

lemma anchor_eq {x y : D} (h : G.gcomp x y) : anchor G x = anchor G y :=
  congrArg (surjInv (block_surj G.glink)) ((block_eq G.glinkC _ _).mpr h)

theorem along {x y : D} (hx : reached G b x) (h : connect (gate G b) x y) :
    reached G b y := by
  have ha := anchor_eq (G := G) (connect_mono (fun _ _ => gate_base) h)
  unfold reached
  rw [← ha]
  exact connect_trans hx h

theorem reach_face (b : D → Bool) {x y : D} (h : G.cface x y) :
    reached G b x ↔ reached G b y :=
  ⟨fun hx => along hx (gate_face b h),fun hy => along hy (gate_face b (G.cfaceC.mp h))⟩

/-- Keep the already reached marks and insert the whole face of y. -/
def offer (G : Hypermap D) (b : D → Bool) (y x : D) : Bool :=
  decide ((reached G b x ∧ b x = true) ∨ G.cface y x)

omit [Fintype D] in
theorem offer_at (G : Hypermap D) (b : D → Bool) (y x : D) :
    offer G b y x = true ↔ (reached G b x ∧ b x = true) ∨ G.cface y x :=
  decide_eq_true_iff

theorem offer_pins (h : G.Plain) (hb : Pins G b) (hbr : G.Bridgeless)
    {y : D} (hy : ¬ reached G b y) : Pins G (offer G b y) := by
  constructor
  · intro x
    unfold offer
    rw [hb.face,← G.cface1r y x,← reach_face b (fconnect1 G.face x)]
  · intro x hx
    rw [Bool.eq_false_iff]
    intro he
    rw [offer_at] at hx he
    rcases hx with h1|h1 <;> rcases he with h2|h2
    · have := hb.apart x h1.2
      rw [h2.2] at this
      contradiction
    · exact hy ((reach_face b h2).mpr (along h1.1 (connect_of_rel
        (Or.inr ⟨rfl,Or.inl h1.2⟩))))
    · exact hy ((reach_face b h1).mpr (along h2.1 (connect_of_rel
        (Or.inr ⟨G.plain_eq h x,Or.inl h2.2⟩))))
    · exact hbr ⟨x,connect_trans (G.cfaceC.mp h1) h2⟩

theorem keep_path {x y : D} (hx : reached G b x) (h : connect (gate G b) x y) (z : D) :
    connect (gate G (offer G b z)) x y := by
  induction h with
  | refl => exact connect_refl _
  | tail p e ih =>
    apply connect_trans ih
    apply connect_of_rel
    have hr := along hx p
    have ht := along hr (connect_of_rel e)
    rcases e with hf|⟨he,ha|ha⟩
    · exact Or.inl hf
    · exact Or.inr ⟨he,Or.inl ((offer_at _ _ _ _).mpr (Or.inl ⟨hr,ha⟩))⟩
    · exact Or.inr ⟨he,Or.inr ((offer_at _ _ _ _).mpr (Or.inl ⟨ht,ha⟩))⟩

lemma start_here (G : Hypermap D) (b : D → Bool) (x : D) : reached G b (anchor G x) := by
  have ha : G.gcomp (anchor G x) x :=
    (block_eq G.glinkC _ _).mp (surjInv_eq (block_surj _) _)
  unfold reached
  rw [anchor_eq ha]
lemma keep (y : D) {x : D} (hx : reached G b x) : reached G (offer G b y) x :=
  keep_path (start_here G b x) hx y

end Xinghan.Plane
