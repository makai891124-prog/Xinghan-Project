import FifteenWheelGap

/-!
整圈两端相接时，从 0、1、2 三个起始值出发，数回到自身的个数。能回返就已保证总点数等于圈长。
-/
namespace Xinghan.Marked.Wheel

abbrev Letter := Nat × Nat

def flow : List Letter → Nat → Option Nat
  | [],i => some i
  | (d,r)::s,i => (advance r (d+i)).bind (flow s)

def tape {α : Type} (s : List α) (d r : α → Nat) : List Letter := s.map fun x => (d x,r x)

theorem flow_ends {α : Type} (x : α) (s : List α) {a : α}
    (e : (x::s).getLast?=some a) (d r : α → Nat) (i j : Nat) :
    flow (tape (x::s) d r) i=some j ↔ ∃ u, legal (r a) u j ∧
      march d r (x::s) i u=true := by
  induction s generalizing x i with
  | nil =>
    simp at e;subst a
    simp [tape,flow,rule,march,and_comm]
  | cons y s ih =>
    change (advance (r x) (d x+i)).bind (flow (tape (y::s) d r))=some j ↔ _
    simp only [march]
    cases h : advance (r x) (d x+i) with
    | none => simp
    | some v => simpa using ih y e v

def back (w : List Letter) (i : Nat) := decide (flow w i=some i)

theorem by_start {α : Type} {x a : α} {s : List α}
    (e : (x::s).getLast?=some a) (d r : α → Nat) (i : Nat) :
    back (tape (x::s) d r) i=(returns (x::s) a d r).any (fun t => t.2==i) := by
  apply Bool.eq_iff_iff.mpr
  rw [back,decide_eq_true_eq,flow_ends _ _ e,List.any_eq_true]
  constructor
  · rintro ⟨u,p,b⟩
    exact ⟨(u,i),List.mem_filter.mpr ⟨all_starts.mpr p,b⟩,by simp⟩
  rintro ⟨⟨u,v⟩,m,b⟩
  change (v==i)=true at b
  have k := beq_iff_eq.mp b
  subst v
  have h := List.mem_filter.mp m
  exact ⟨u,all_starts.mp h.1,h.2⟩

def fixed (w : List Letter) := (back w 0).toNat+(back w 1).toNat+(back w 2).toNat

theorem count_start (r : Nat) (f : Nat × Nat → Bool) :
    let z := (starts r).filter f
    (z.any (fun t => t.2==0)).toNat+(z.any (fun t => t.2==1)).toNat+
      (z.any (fun t => t.2==2)).toNat=z.length := by
  match r with
  | 0 => cases h : f (1,0) <;> cases k : f (0,1) <;> simp [starts,h,k]
  | 1 => cases h : f (2,0) <;> cases k : f (0,2) <;> simp [starts,h,k]
  | 2 => cases h : f (2,1) <;> cases k : f (1,2) <;> simp [starts,h,k]
  | _+3 => rfl

theorem fixed_count {α : Type} {x a : α} {s : List α}
    (e : (x::s).getLast?=some a) (d r : α → Nat) :
    fixed (tape (x::s) d r)=(returns (x::s) a d r).length := by
  rw [fixed,by_start e,by_start e,by_start e]
  exact count_start (r a) (fun t => march d r (x::s) t.2 t.1)

theorem charge {w : List Letter} {i j : Nat} (h : flow w i=some j) :
    (w.map Prod.fst).sum+(w.map Prod.snd).sum+i = w.length+j := by
  induction w generalizing i with
  | nil => simp [flow] at h; simp [h]
  | cons p w ih =>
    obtain ⟨d,r⟩ := p
    rw [flow] at h
    cases k : advance r (d+i) with
    | none => simp [k] at h
    | some v =>
      rw [k,Option.bind_some] at h
      obtain ⟨u,t,b⟩ := (rule _ _ _).mp k
      have z := ih h
      unfold legal at b
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem small_letters {w : List Letter} {i j : Nat} (h : flow w i=some j) :
    ∀ l∈w, l.1≤2 ∧ l.2≤2 := by
  induction w generalizing i with
  | nil => simp
  | cons p w ih =>
    obtain ⟨d,r⟩ := p
    rw [flow] at h
    cases k : advance r (d+i) with
    | none => simp [k] at h
    | some v =>
      rw [k,Option.bind_some] at h
      obtain ⟨u,t,b⟩ := (rule _ _ _).mp k
      unfold legal at b
      intro l m
      rcases List.mem_cons.mp m with rfl|m
      · change d≤2 ∧ r≤2
        omega
      exact ih h _ m

theorem at_most_two {w : List Letter} (n : w≠[]) : fixed w≤2 := by
  cases w with
  | nil => contradiction
  | cons x s =>
    have e := List.getLast?_eq_some_getLast (l:=x::s) (by simp)
    have h : tape (x::s) Prod.fst Prod.snd=x::s := by simp [tape]
    rw [←h,fixed_count e]
    exact two_routes ..

def solo (w : List Letter) := (decide (fixed w=1)).toNat
def twin (w : List Letter) :=
  (back w 0 && back w 1).toNat+(back w 0 && back w 2).toNat+(back w 1 && back w 2).toNat

theorem exact_sub {w : List Letter} (n : w≠[]) :
    solo w+2*twin w=fixed w := by
  have h := at_most_two n
  unfold solo twin
  unfold fixed at *
  cases a : back w 0 <;> cases b : back w 1 <;> cases c : back w 2 <;> simp_all

theorem indicators {α : Type} [DecidableEq α] {x a : α} {s : List α}
    (h : (x::s).Nodup) (e : (x::s).getLast?=some a) {d r : α → Nat}
    (b : timesUsed (x::s) d+timesUsed (x::s) r=(x::s).length) :
    solo (tape (x::s) d r)=1 ↔ doubled (x::s) (allRows r x a s) d=1 := by
  rw [solo,fixed_count e,return_iff h e b];simp

end Xinghan.Marked.Wheel
