import FifteenCutQuestion

/-!
长度不必透露历史。十五种非空作用在任意相同长度两列以上都能实现。在第一列后补一个保持作用的单位步骤。
-/
namespace Xinghan.Marked.Cut

open Wheel

def delay (a : Nat) : Letter := if a=3 then (0,1) else (1,0)

theorem stable {a : Nat} (b : a=0 ∨ a=1 ∨ a=3) :
    same (make [a]++[delay a]) (make [a]) := by
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases b with rfl|rfl|rfl <;> rfl

theorem delay_shift (a k : Nat) : shift (List.replicate k (delay a))=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show List.replicate (k+1) (delay a)=[delay a]++List.replicate k (delay a) from
      List.replicate_succ,shift_join,ih]
    unfold delay
    split <;> rfl

def pad (a : Nat) (s : List Nat) (k : Nat) :=
  make [a] ++ List.replicate k (delay a) ++ make s

theorem pad_degree (a : Nat) (s : List Nat) (k : Nat) :
    (pad a s k).length=1+k+s.length ∧ shift (pad a s k)=shift (make (a::s)) := by
  constructor
  · simp [pad,make];omega
  change shift _=shift (make [a]++make s)
  rw [pad,shift_join,shift_join,delay_shift,Int.add_zero,shift_join]

theorem unchanged {a : Nat} (p : a=0 ∨ a=1 ∨ a=3) (k) (s : List Nat) :
    same (pad a s k) (make (a::s)) := by
  induction k with
  | zero => intro i _;rfl
  | succ k ih =>
    have q := congruent (stable p) [] (List.replicate k (delay a)++make s)
    simp only [List.nil_append,List.append_assoc,List.singleton_append] at q
    intro i l
    exact (q i l).trans (ih i l)

def specimen : Nat → Nat × List Nat
  | 0 => (0,[8])
  | 1 => (0,[0])
  | 2 => (0,[3])
  | 3 => (3,[0])
  | 4 => (0,[1])
  | 5 => (1,[3])
  | 6 => (0,[2])
  | 7 => (1,[1])
  | 8 => (0,[4])
  | 9 => (3,[3])
  | 10 => (0,[6])
  | 11 => (1,[2])
  | 12 => (0,[5])
  | 13 => (1,[6])
  | _ => (1,[5])

def padded (k : Nat) (p : Nat × List Nat) := pad p.1 p.2 k
def number (i : Nat) := if i<11 then i else i+1

theorem fifteen (k i : Nat) (h : i<15) :
    (padded k (specimen i)).length=k+2 ∧ key (padded k (specimen i))=number i := by
  have all : ∀ j : Fin 15,
      let t := specimen j
      (t.1=0 ∨ t.1=1 ∨ t.1=3) ∧ t.2.length=1 ∧ key (make (t.1::t.2))=number j := by decide
  obtain ⟨p,l,u⟩ := all ⟨i,h⟩
  change (specimen i).2.length=1 at l
  unfold padded
  rw [(pad_degree ..).1,same_key (unchanged p _ _)]
  exact ⟨by omega,u⟩

theorem short_chain {u : Strip} (h : u≠[]) : key u≠11 := by
  intro e
  have a : same u [] := faithful e
  have b : fixed u=3 := (gives_same a).trans rfl
  have l := at_most_two h
  omega

theorem fixed_width (k b : Nat) (f : Strip → Nat) (size : ∀ u, u.length=k+2 → f u<2^b)
    (h : ∀ u v, u.length=k+2 → v.length=k+2 → f u=f v → matched u v) : 4≤b := by
  have e : 15≤2^b := by
    apply bits_bound (fun i => f (padded k (specimen i)))
      (fun i l => size _ (fifteen k i l).1)
    intro i hi j hj s
    have g := (key_complete _ _).mp (h _ _ (fifteen k i hi).1 (fifteen k j hj).1 s)
    rw [(fifteen _ _ hi).2,(fifteen _ _ hj).2] at g
    unfold number at g
    split at g <;> split at g <;> omega
  by_cases l : b≤3
  · have g : 2^b≤8 := Nat.pow_le_pow_right (by decide) l
    omega
  omega

end Xinghan.Marked.Cut
