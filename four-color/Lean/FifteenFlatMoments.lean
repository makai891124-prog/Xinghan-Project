import FifteenSectorPairs

/-!
一张表中的每一行是同一批位置上的二进制投影。允许重复读同一列，暗到 d 次表示包括空表在内的这些乘积求和都是零。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}
abbrev Table (ι : Type) := List (Mask ι)

def test (q : List ι) (x : Mask ι) : Bool := q.all x
def moment (s : Table ι) (q : List ι) := parity (test q) s
def dark (s : Table ι) (d : Nat) := ∀ q : List ι, q.length≤d → moment s q=false

def linear (w : List ι) (x : Mask ι) : Bool := parity x w
def side (s : Table ι) (w : List ι) (b : Bool) :=
  s.filter fun x => decide (linear w x=b)

theorem same {α : Type} (s : List α) (f g : α → Bool) (h : ∀ x ∈ s, f x=g x) :
    parity f s = parity g s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity,parity,h _ (by simp),ih (fun x v => h _ (by simp [v]))]

theorem empty {α : Type} (s : List α) :
    parity (fun _ => false) s=false := by induction s <;> simp_all [parity]

theorem add {α : Type} (s : List α) (f g : α → Bool) :
    parity (fun x => f x ^^ g x) s = (parity f s ^^ parity g s) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [parity,parity,parity,ih];exact interchange _ _ _ _

theorem select {α : Type} (s : List α) (f g : α → Bool) :
    parity f (s.filter g)=parity (fun x => g x && f x) s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases h : g a <;> simp [h,ih,parity]

theorem length_sum (s : Table ι) (w : List ι) :
    (side s w false).length+(side s w true).length=s.length := by
  unfold side
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases h : linear w a <;> simp [h] at * <;> omega

theorem constant_term (s : Table ι) :
    moment s []=decide (s.length%2=1) := by
  unfold moment
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity,ih,List.length_cons]
    apply Bool.eq_iff_iff.mpr
    simp [test];omega

theorem linear_factor {s : Table ι} {d} (h : dark s (d+1)) (w q : List ι)
    (u : q.length≤d) :
    parity (fun x => linear w x && test q x) s=false := by
  induction w with
  | nil => exact empty _
  | cons i l ih =>
    have f (x : Mask ι) :
        (linear (i::l) x && test q x)=(test (i::q) x ^^ linear l x && test q x) := by
      simp [linear,test,parity,Bool.and_xor_distrib_right]
    simp only [f,add,ih,Bool.xor_false]
    exact h _ (by simp [u])


theorem dark_half {s : Table ι} {d} (h : dark s (d+1)) (w : List ι) (b : Bool) :
    dark (side s w b) d := by
  intro q u
  unfold moment side; rw [select]
  cases b with
  | true => simpa using linear_factor h w q u
  | false =>
    have a (x : Mask ι) : (decide (linear w x=false) && test q x) =
        (test q x ^^ linear w x && test q x) := by
      cases linear w x <;> cases test q x <;> rfl
    simp only [a,add,linear_factor h w q u,Bool.xor_false]
    exact h _ (by omega)

theorem at_least_two {s : Table ι} {d} (h : dark s d) (p : s≠[]) :
    2≤s.length := by
  have t := h [] (Nat.zero_le _)
  rw [constant_term] at t
  have e : s.length≠0 := fun u => p (List.eq_nil_of_length_eq_zero u)
  simp at t;omega

theorem split_column {s : Table ι} (f : s.Nodup) (a : 2≤s.length) :
    ∃ i : ι, side s [i] true ≠ [] ∧ side s [i] false ≠ [] := by
  match s with
  | [] => simp at a
  | [_] => simp at a
  | x::y::s =>
    have n : x≠y := fun b => (List.nodup_cons.mp f).1 (by simp [b])
    obtain ⟨i,l⟩ : ∃ i, x i≠y i := by
      apply Classical.byContradiction;intro u
      exact n (funext fun j => by
        apply Classical.byContradiction; intro w;exact u ⟨j,w⟩)
    refine ⟨i,?_⟩
    cases b : x i <;> cases c : y i <;>
      simp [b,c,side,linear,parity] at *


theorem distinct_side {s : Table ι} (f : s.Nodup) (w : List ι) (b : Bool) :
    (side s w b).Nodup := List.Nodup.sublist List.filter_sublist f

theorem lower {s : Table ι} {d : Nat} (f : s.Nodup) (h : dark s d) (p : s≠[]) :
    2^(d+1)≤s.length := by
  induction d generalizing s with
  | zero => exact at_least_two h p
  | succ d ih =>
    obtain ⟨i,u,v⟩ := split_column f (at_least_two h p)
    have x := ih (distinct_side f [i] true) (dark_half h _ _) u
    have y := ih (distinct_side f [i] false) (dark_half h _ _) v
    have z := length_sum s [i]
    rw [Nat.pow_succ];omega

def uniform (s : Table ι) := ∀ w, side s w false=[] ∨ side s w true=[] ∨
    (side s w false).length=(side s w true).length

theorem balanced {s : Table ι} {d : Nat} (f : s.Nodup) (h : dark s d)
    (p : s.length=2^(d+1)) : uniform s := by
  intro w
  by_cases x : side s w false=[]
  · exact .inl x
  by_cases y : side s w true=[]
  · exact .inr (.inl y)
  refine .inr (.inr ?_)
  have t := length_sum s w
  have u : (side s w false).length≠0 := fun e => x (List.eq_nil_of_length_eq_zero e)
  have v : (side s w true).length≠0 := fun e => y (List.eq_nil_of_length_eq_zero e)
  cases d with
  | zero => simp at p;omega
  | succ d =>
    have a := lower (distinct_side f _ _) (dark_half h _ _) x
    have b := lower (distinct_side f _ _) (dark_half h _ _) y
    rw [Nat.pow_succ] at p;omega

end Xinghan.Marked.Flat
