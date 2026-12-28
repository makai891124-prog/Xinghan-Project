import FifteenWindow

/-!
一个有限代数模型。圆盘种子取值于 Q 的三个单位。
由两条旧带合出一条新带时，旧带颜色之和就是新带颜色，相等时贡献为零。
给每条拉链一个线性因子。两半闭合后，每个种子还要乘一次自身。
这里证明系数提取，曲面解释及其假设见 marked/foam.md。
-/

namespace Xinghan.Marked
open Q
variable {S : Type}

def wire : List S → (S → P) → Q
  | [], _ => 0
  | i::l, c => exp (c i) + wire l c

def gates : List (List S) → Row S
  | [], _ => 1
  | l::ls, c => wire l c * gates ls c

def used (s : List S) (ls : List (List S)) := ∀ l ∈ ls, ∀ i ∈ l, i ∈ s

def timesUsed : List S → (S → Nat) → Nat
  | [], _ => 0
  | i::s, d => d i + timesUsed s d

def degreeZero (s : List S) (ls : List (List S)) (d : S → Nat) :=
  timesUsed s d + ls.length = 2 * s.length

def cubeRoot : Nat → P
  | 0 => .z
  | n+1 => cubeRoot n + .a

def cupShift (d : S → Nat) : S → P := fun x => cubeRoot (d x + 1)

theorem root_remainder (k : Nat) : dots (cubeRoot k) = k % 3 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have t : (n+1)%3 = (n%3+1)%3 := by omega
    rw [cubeRoot,t,← ih]
    cases cubeRoot n <;> rfl

theorem root_cup (k : Nat) : cubeRoot (k+1) = .z ↔ k%3 = 2 := by
  have t (j : P) : j = .z ↔ dots j = 0 := by cases j <;> decide
  rw [t,root_remainder]; omega

theorem exact_two (s : List S) (d : S → Nat) (le : timesUsed s d ≤ 2*s.length)
    (h : ∀ x ∈ s, d x % 3 = 2) : timesUsed s d = 2*s.length ∧ ∀ x ∈ s, d x = 2 := by
  induction s with
  | nil => simp [timesUsed]
  | cons i s ih =>
    have r := h i List.mem_cons_self
    rw [timesUsed,List.length_cons] at le ⊢
    obtain ⟨a,b⟩ := ih (by omega) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨by omega,fun x m => (List.mem_cons.mp m).elim (fun e => by rw [e]; omega) (b _)⟩

theorem cup_last (s : List S) (d : S → Nat) (le : timesUsed s d ≤ 2*s.length) :
    delta s (cupShift d) = if s.all (fun x => decide (d x = 2)) then 1 else 0 := by
  unfold delta
  have eq : s.all (fun x => decide (cupShift d x = .z)) = true ↔
      s.all (fun x => decide (d x = 2)) = true := by
    simp only [List.all_eq_true,decide_eq_true_eq,cupShift,root_cup]
    exact ⟨fun h => (exact_two _ _ le h).2,fun h i a => by rw [h i a]⟩
  simp only [eq]

def aggregate {A : Type} : List S → (S → A → Q) → A → Q
  | [], _, _ => 0
  | x::xs, f, k => f x k + aggregate xs f k

theorem aggregate_ext {A : Type} (l : List S) (f g : S → A → Q) (k : A)
    (h : ∀ x ∈ l, f x k = g x k) : aggregate l f k = aggregate l g k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [aggregate,aggregate,h x List.mem_cons_self,ih (fun y m => h y (List.mem_cons_of_mem _ m))]

variable [DecidableEq S]

def raiseAt (i : S) (d : S → Nat) : S → Nat := fun x => if x = i then d x+1 else d x

def coefficient (s : List S) : List (List S) → (S → Nat) → Q
  | [], d => if s.all (fun x => decide (d x = 2)) then 1 else 0
  | l::ls, d => aggregate l (fun i r => coefficient s ls (raiseAt i r)) d

def doubled (s : List S) (ls : List (List S)) (d : S → Nat) :=
  read s (gates ls) (cupShift d)

theorem raised (i : S) (d : S → Nat) :
    cupShift (raiseAt i d) = bump i .a (cupShift d) := by
  funext x
  by_cases h : x = i
  · subst x; rw [bump_at]; simp only [cupShift,raiseAt,↓reduceIte,cubeRoot]
  rw [bump_off h]; simp [cupShift,raiseAt,h]

theorem uses_raised (s : List S) (hs : s.Nodup) {i : S} (hi : i ∈ s) (d : S → Nat) :
    timesUsed s (raiseAt i d) = timesUsed s d + 1 := by
  induction s with
  | nil => simp at hi
  | cons x s ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp hs
    rw [timesUsed,timesUsed]
    rcases List.mem_cons.mp hi with rfl|m
    · have off (u : List S) (k : i ∉ u) : timesUsed u (raiseAt i d) = timesUsed u d := by
        induction u with
        | nil => rfl
        | cons y u z =>
          simp only [List.mem_cons,not_or] at k
          rw [timesUsed,timesUsed,z k.2,show raiseAt i d y = d y by simp [raiseAt,Ne.symm k.1]]
      rw [off s n,show raiseAt i d i = d i + 1 by simp [raiseAt]]; omega
    rw [ih t m,show raiseAt i d x = d x by
      simp [raiseAt,show x ≠ i from fun e => n (e.symm ▸ m)]]
    omega

theorem gate_expansion (s : List S) (hs : s.Nodup) (l : List S) (h : ∀ i ∈ l, i ∈ s)
    (ls : List (List S)) (d : S → Nat) :
    doubled s (l::ls) d = aggregate l (fun i r => doubled s ls (raiseAt i r)) d := by
  induction l with
  | nil =>
    change read s (fun c => wire [] c * gates ls c) (cupShift d) = 0
    simp only [wire,zero_mul,read_zero]
  | cons i l ih =>
    have e : gates ((i::l)::ls) = fun c => exp (.a * c i) * gates ls c + gates (l::ls) c := by
      funext c; rw [gates,wire,spread,atimes,gates]
    rw [aggregate,← ih (fun j m => h j (List.mem_cons_of_mem _ m))]
    unfold doubled
    rw [e,read_add,read_shift _ hs _ (h i List.mem_cons_self),raised]

theorem closed_coefficient (s : List S) (hs : s.Nodup) (ls : List (List S))
    (u : used s ls) (d : S → Nat) (g : degreeZero s ls d) :
    doubled s ls d = coefficient s ls d := by
  induction ls generalizing d with
  | nil =>
    simp only [degreeZero,List.length_nil,Nat.add_zero] at g
    rw [doubled,show gates ([] : List (List S)) = fun _ => 1 from rfl,read_one,coefficient,cup_last _ _ (Nat.le_of_eq g)]
  | cons l ls ih =>
    have h := u l List.mem_cons_self
    rw [gate_expansion _ hs _ h,coefficient]
    apply aggregate_ext
    intro i m
    apply ih (fun v k => u v (List.mem_cons_of_mem _ k))
    rw [degreeZero,uses_raised _ hs (h i m)]
    rw [degreeZero,List.length_cons] at g
    omega

end Xinghan.Marked
