import TreeBoundary

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

def beginWith (a : Shape) : Shape → Shape
  | leaf => fork a leaf
  | fork l r => fork (beginWith a l) r

def endWith (a : Shape) : Shape → Shape
  | leaf => fork leaf a
  | fork l r => fork l (endWith a r)

def enters (z : Hue) (s : List Hue) (q : Hue) := ∀ v t, s ++ [q] = v :: t → z ≠ v
def leaves (z : Hue) (s : List Hue) (p : Hue) := ∀ v t, p :: s = t ++ [v] → v ≠ z

lemma enters_side (k : Strip T z s y) (n : 0 < deg T) (q : Hue) : enters z s q := by
  have d := strip_len k
  have a := walk_strip k
  intro v t e
  cases s with
  | nil => simp at d; omega
  | cons u s =>
    rw [List.cons_append,List.cons.injEq] at e
    exact e.1 ▸ (show z ≠ u from a.1)

lemma leaves_side (k : Strip T x s z) (n : 0 < deg T) (p : Hue) : leaves z s p := by
  have d := strip_len k
  have a := walk_strip k
  intro v t e
  induction s using List.reverseRecOn with
  | nil => simp at d; omega
  | append_singleton s u _ =>
    rw [←List.cons_append] at e
    have e' := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at e'
    exact e'.1 ▸ (show u ≠ z from (walk_join.mp a).2)

lemma prepend (k : Strip U p s q) (t : Strip A p w z) (e : enters z s q) :
    Strip (beginWith A U) p (w ++ z :: s) q := by
  induction k with
  | base h => exact .split t (.base (e _ _ rfl)) h
  | @split l r p v q a b f g h il _ =>
    have u : enters z a v := by
      intro x c j
      apply e x (c ++ (b ++ [q]))
      rw [List.append_assoc,List.cons_append,←List.singleton_append,←List.append_assoc,j,
        List.cons_append]
    have d := Strip.split (il t u) g h
    simpa only [beginWith,List.append_assoc,List.cons_append] using d

lemma postpend (k : Strip U p s q) (t : Strip A z w q) (e : leaves z s p) :
    Strip (endWith A U) p (s ++ z :: w) q := by
  induction k with
  | base h => exact .split (.base (e _ [] rfl)) t h
  | @split l r p v q a b f g h _ ir =>
    have u : leaves z b v := by
      intro x c j
      apply e x (p :: (a ++ c))
      rw [List.cons_append,List.append_assoc,←j]
    have d := Strip.split f (ir t u) h
    simpa only [endWith,List.append_assoc,List.cons_append] using d

theorem grow_left (g : secure T U I J) (m : 0 < deg T) (a : secure l A K H) :
    secure (fork l T) (beginWith A U) (¬ I) J := by
  intro p q x y h v t
  obtain ⟨z,c,b,e,k⟩ := shift_left h t
  obtain ⟨s,u,w⟩ := g h b k
  obtain ⟨d,f,j⟩ := a e.symm c.symm (.inr (.inl rfl))
  exact ⟨_,.split f u v,prepend w j (enters_side u m q)⟩

theorem grow_right (g : secure T U I J) (m : 0 < deg T) (a : secure r A K H) :
    secure (fork T r) (endWith A U) I (¬ J) := by
  intro p q x y h v t
  obtain ⟨z,c,b,e,k⟩ := shift_right h t
  obtain ⟨s,u,w⟩ := g h c.symm k
  obtain ⟨d,f,j⟩ := a e b (.inl rfl)
  exact ⟨_,.split u f v,postpend w j (leaves_side u m p)⟩

end Canopy

end Xinghan.Plane
