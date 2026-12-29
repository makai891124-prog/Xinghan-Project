import FifteenFlatStars

/-!
变化边沿相反读数的链传播。回到同一条边需要偶数步，每个圈只需取一个代表。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

inductive Chain (s : Table ι) (a : ι) : ι → Nat → Prop
  | stop : Chain s a a 0
  | next {b c n} : Chain s a b n → opposite s b c → Chain s a c (n+1)

theorem follows {s : Table ι} {a b n} (h : Chain s a b n) {x} (p : x ∈ s) :
    x b=(x a ^^ decide (n%2=1)) := by
  induction h with
  | stop => simp
  | @next b c n v t ih =>
    have r := t x p
    have e : (n+1)%2=1 ↔ ¬(n%2=1) := by omega
    simp only [e,decide_not]
    rw [ih] at r
    have k : ∀ a b c : Bool, (a ^^ b)≠c → c=(a ^^ (!b)) := by decide
    exact k _ _ _ r

theorem even {s : Table ι} {a n} (h : Chain s a a n) (p : s≠[]) :
    n%2=0 := by
  obtain ⟨x,f⟩ := List.exists_mem_of_ne_nil _ p
  have c := follows h f
  cases d : x a <;> simp [d] at c <;> omega

theorem synchronize {s : Table ι} {a b n} (h : Chain s a b n) {x y}
    (p : x ∈ s) (q : y ∈ s) :
    (x a ^^ y a)=(x b ^^ y b) := by
  rw [follows h p,follows h q]
  have r : ∀ a b c : Bool, (a ^^ b)=((a ^^ c) ^^ (b ^^ c)) := by decide
  exact r _ _ _

def separates (s : Table ι) (l : List ι) :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ l, x i=y i) → x=y

def covers (s : Table ι) (l : List ι) :=
  ∀ i, moves s i → ∃ j ∈ l, ∃ n, Chain s j i n

theorem from_cycles {s : Table ι} {l} (h : covers s l) : separates s l := by
  intro x u y v r
  funext i
  apply Classical.byContradiction; intro m
  obtain ⟨j,p,n,t⟩ := h i ⟨x,u,y,v,m⟩
  exact m (by rw [follows t u,follows t v,r j p])


theorem restrict {s : Table ι} {a l} (r : separates s (a::l)) (b) :
    separates (side s [a] b) l := by
  intro x u y v h
  obtain ⟨p,m⟩ := side_mem.mp u
  obtain ⟨q,n⟩ := side_mem.mp v
  apply r x p y q
  intro i t
  rcases List.mem_cons.mp t with rfl|t
  · simpa [linear,parity] using m.trans n.symm
  exact h i t

theorem size {s : Table ι} {l} (f : s.Nodup) (r : separates s l) :
    s.length≤2^l.length := by
  induction l generalizing s with
  | nil =>
    match s with
    | [] | [_] => simp
    | x::y::s =>
      have t := r x (by simp) y (by simp) (by simp)
      exact False.elim ((List.nodup_cons.mp f).1 (by simp [t]))
  | cons a l ih =>
    have m := ih (distinct_side f _ _) (restrict r false)
    have n := ih (distinct_side f _ _) (restrict r true)
    have := length_sum s [a]
    rw [List.length_cons,Nat.pow_succ];omega

theorem loops_needed {s : Table ι} {d l} (f : s.Nodup) (p : s≠[]) (c : covers s l)
    (g : dark s d) : d+1≤l.length := by
  have q := Nat.le_trans (lower f g p) (size f (from_cycles c))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp q

end Xinghan.Marked.Flat
