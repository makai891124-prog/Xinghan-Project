import FifteenTwigGraph

/-!
已删树的全部外接端点组成一个异或和。重复的端点按原次序保留，同一变量只取同一个读数。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

def tips (l : List S) := l.map (fun a => [a])

def edges (g : S → S → Bool) : List S → List (List S)
  | [] => []
  | a::l => surround a (tips (near g a l)) (edges g l)

def front (g : S → S → Bool) : List S → List S → List S
  | [], _ => []
  | a::t,s => near g a s ++ front g t s

theorem tips_used (g : S → S → Bool) (x : S) (s : List S) :
    used s (tips (near g x s)) := by
  intro l m i h
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
  obtain rfl := List.mem_singleton.mp h
  exact (near_mem.mp k).1

theorem edges_used (g : S → S → Bool) (s : List S) : used s (edges g s) := by
  induction s with
  | nil => intro _ m; contradiction
  | cons a u ih => exact surround_used ih (tips_used _ _ _)

theorem edges_len (g : S → S → Bool) (x : S) (s : List S) :
    (edges g (x::s)).length = (near g x s).length + (edges g s).length := by
  simp only [edges,surround,tips,List.length_append,List.length_map]

theorem front_one (g : S → S → Bool) (x : S) (s : List S) :
    front g [x] s = near g x s := by simp [front]

def copies (z : Q) : Nat → Q
  | 0 => 0
  | n+1 => z + copies z n

theorem odd_copies {n : Nat} (z : Q) (k : n = 1 ∨ n = 3) : copies z n = z := by
  rcases k with rfl|rfl <;> simp only [copies,add0,doubleQ]

theorem swap_mid (a b c : Q) : a+(b+c) = b+(a+c) := by
  rw [← assocQ,plusQ a,assocQ]

variable [DecidableEq S]

theorem split_front (h : Simple g) (f : x ∉ s) (t : List S) (c : S → P) (u : P) :
    wire (front g t (x::s)) (put x u c) =
      copies (exp u) (near g x t).length + wire (front g t s) c := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have k : x ∉ near g a s := fun m => f (near_mem.mp m).1
    rw [front,front,wire_join,wire_join,ih]
    by_cases e : g x a
    · rw [near_pos (h.rev e),near_pos e,wire,put_at,wire_off _ k,
          List.length_cons,copies,assocQ,assocQ,swap_mid (wire _ _)]
    rw [near_neg (fun v => e (h.rev v)),near_neg e,wire_off _ k,swap_mid]

theorem out_gate (g : S → S → Bool) (f : x ∉ s) (c : S → P) (u : P) :
    gates (edges g (x::s)) (put x u c) =
      gates (edges g s) c * exposed u (tips (near g x s)) c :=
  surround_show f (edges_used _ _) (tips_used _ _ _) c u

theorem both_gates (h : Simple g) (f : x ∉ s)
    (odd : (near g x t).length = 1 ∨ (near g x t).length = 3) (c : S → P) (u : P) :
    gates (front g t (x::s) :: edges g (x::s)) (put x u c) =
      gates (edges g s) c * exposed u (front g t s :: tips (near g x s)) c := by
  rw [gates,split_front h f,odd_copies _ odd,out_gate _ f,exposed,← massoc,
      prodQ _ (gates _ _),massoc]

end Xinghan.Marked.Twig
