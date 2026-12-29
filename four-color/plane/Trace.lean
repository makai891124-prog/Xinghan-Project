import Spanning

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} {G : Hypermap D} {b : D → Bool}


def free (G : Hypermap D) (b : D → Bool) (x : D) := b x = false ∧ b (G.edge x) = false

def bit (x t : D) : Bool := decide (t = x)
def pair (x y t : D) : Bool := bit x t ^^ bit y t
def diff (G : Hypermap D) (s : D → Bool) (t : D) : Bool := s t ^^ s (G.face t)

/-- A path of allowed steps carries a parity certificate. Its two ends are
    the only possible imbalance. The path need not be simple. -/
structure Trace (G : Hypermap D) (b : D → Bool) (x y : D) (u s : D → Bool) : Prop where
  symmetric : ∀ t, u (G.edge t) = u t
  away : ∀ t, free G b t → u t = false
  rule : ∀ t, diff G s t = (u t ^^ pair x y t)

variable {x y w : D} {u v s r : D → Bool}

lemma pair_join (x y w t : D) : (pair x y t ^^ pair y w t) = pair x w t := by
  simp [pair]

lemma diff_sum (G : Hypermap D) (s r : D → Bool) (t : D) :
    diff G (fun x => s x ^^ r x) t = (diff G s t ^^ diff G r t) := by
  unfold diff
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide)
    _ _ _ _

lemma Trace.join (h1 : Trace G b x y u s) (h2 : Trace G b y w v r) :
    Trace G b x w (fun t => u t ^^ v t) (fun t => s t ^^ r t) := by
  refine ⟨fun t => by rw [h1.symmetric,h2.symmetric],
    fun t ht => by rw [h1.away _ ht,h2.away _ ht];rfl,?_⟩
  intro t
  rw [diff_sum,h1.rule,h2.rule]
  rw [(show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide)
    (u t),pair_join]

variable [Fintype D]

lemma Trace.across (h : G.Plain) (hx : b x = true ∨ b (G.edge x) = true) :
    Trace G b x (G.edge x) (pair x (G.edge x)) (fun _ => false) := by
  constructor
  · intro t
    have he : G.edge t = x ↔ t = G.edge x := by
      rw [← G.edgeI.eq_iff (a := t) (b := G.edge x),G.plain_eq h]
    unfold pair bit
    simp only [he,G.edgeI.eq_iff]
    exact Bool.xor_comm _ _
  · intro t ht
    have h1 : t ≠ x := by
      intro he
      subst x
      rcases hx with e|e
      · rw [ht.1] at e
        contradiction
      · rw [ht.2] at e
        contradiction
    have h2 : t ≠ G.edge x := by
      intro he
      subst t
      unfold free at ht
      rw [G.plain_eq h] at ht
      rcases hx with e|e
      · rw [ht.2] at e
        contradiction
      · rw [ht.1] at e
        contradiction
    simp [pair,bit,h1,h2]
  · intro t
    simp [diff]

theorem path_trace (h : G.Plain) (p : connect (gate G b) x y) :
    ∃ u s, Trace G b x y u s := by
  induction p with
  | refl =>
    exact ⟨fun _ => false,fun _ => false,fun _ => rfl,fun _ _ => rfl,
      fun _ => by simp [diff,pair]⟩
  | tail p' e ih =>
    rename_i z t
    obtain ⟨u,s,hu⟩ := ih
    rcases e with he|⟨he,hx⟩
    · subst t
      have hv : Trace G b z (G.face z) (fun _ => false) (bit (G.face z)) := by
        refine ⟨fun _ => rfl,fun _ _ => rfl,?_⟩
        intro t
        simp [diff,bit,pair,G.faceI.eq_iff,Bool.xor_comm]
      exact ⟨_,_,hu.join hv⟩
    · subst t
      exact ⟨_,_,hu.join (Trace.across h hx)⟩

end Xinghan.Plane
