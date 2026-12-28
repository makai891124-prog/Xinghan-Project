import FifteenFilm

/-!
一个变量出现零次、一次、两次时，分别补二点、一点、零点。
若恰好三次，取平方项，把三个余式相加。此法只给充分证书。
失败不意味着没有其他放点法或手术次序。
-/

namespace Xinghan.Marked
open Q

variable {S : Type}

def exposed (t : P) : List (List S) → Row S
  | [], _ => 1
  | a::l,c => (exp t + wire a c) * exposed t l c

def nextSheet (rest : List (List S)) [DecidableEq S] :
    List (List S) → Option (Nat × List (List S))
  | [] => some (2,rest)
  | [_] => some (1,rest)
  | [_,_] => some (0,rest)
  | [a,b,c] => some (0,cancelSeeds (a++b++c)::rest)
  | _ => none

def weigh (m : Nat) (l : List (List S)) (c : S → P) :=
  step (cubeRoot (m+1)) (exposed .z l c) (exposed .a l c) (exposed .b l c)

theorem one_exposed (x : Q) :
    step .b (exp .z+x) (exp .a+x) (exp .b+x) = 1 := by
  rcases x with _|(_|_|_) <;> rfl

theorem two_exposed (x y : Q) :
    step .a ((exp .z+x)*(exp .z+y)) ((exp .a+x)*(exp .a+y))
      ((exp .b+x)*(exp .b+y)) = 1 := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rfl

theorem three_exposed (x y z : Q) :
    step .a ((exp .z+x)*((exp .z+y)*(exp .z+z))) ((exp .a+x)*((exp .a+y)*(exp .a+z)))
      ((exp .b+x)*((exp .b+y)*(exp .b+z))) = x+y+z := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rcases z with _|(_|_|_) <;> rfl

variable [DecidableEq S]

theorem next_rule {r l u : List (List S)} {m : Nat}
    (h : nextSheet r l = some (m,u)) :
    m + (l.length + r.length) = u.length + 2 ∧
    ∀ c, weigh m l c * gates r c = gates u c := by
  match l with
  | [] =>
    simp only [nextSheet,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨by simp [Nat.add_comm],fun c => one_mul _⟩
  | [a] =>
    simp only [nextSheet,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨by simp; omega,fun c => ?_⟩
    simp only [weigh,exposed,mul1,show cubeRoot 2 = .b from rfl,one_exposed,one_mul]
  | [a,b] =>
    simp only [nextSheet,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨by simp; omega,fun c => ?_⟩
    simp only [weigh,exposed,mul1,show cubeRoot 1 = .a from rfl,two_exposed,one_mul]
  | [a,b,k] =>
    simp only [nextSheet,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨by simp; omega,fun c => ?_⟩
    simp only [weigh,exposed,mul1,show cubeRoot 1 = .a from rfl,three_exposed]
    rw [gates,cancel_wire,wire_join,wire_join]
  | _::_::_::_::_ => simp [nextSheet] at h

def isolate (x : S) : List (List S) → List (List S) × List (List S)
  | [] => ([],[])
  | a::ls =>
    let t := isolate x ls
    if x ∈ a then (a.erase x :: t.1,t.2) else (t.1,a :: t.2)

theorem isolate_size (x : S) (ls : List (List S)) :
    (isolate x ls).1.length + (isolate x ls).2.length = ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [isolate]
    split <;> simp only [List.length_cons] <;> omega

theorem wire_off {x : S} (l : List S) (h : x ∉ l) (c : S → P) (t : P) :
    wire l (put x t c) = wire l c := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [wire,wire,put_off (Ne.symm h.1),ih h.2]

theorem wire_drop {x : S} (l : List S) (h : l.Nodup) (e : x ∈ l) (c : S → P) (t : P) :
    wire l (put x t c) = exp t + wire (l.erase x) c := by
  rw [← wire_off _ h.not_mem_erase c t,erase_wire _ e,put_at,← assocQ,doubleQ,zero_add]

theorem isolate_gates (x : S) (ls : List (List S)) (h : ∀ a ∈ ls, a.Nodup)
    (t : P) (c : S → P) : gates ls (put x t c) =
    gates (isolate x ls).2 c * exposed t (isolate x ls).1 c := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have z := h a List.mem_cons_self
    rw [gates,ih (fun y m => h y (List.mem_cons_of_mem _ m))]
    simp only [isolate]
    split
    next e =>
      rw [wire_drop a z e,exposed,← massoc,prodQ _ (gates _ _),massoc]
    next e => rw [wire_off _ e,gates,massoc]

theorem read_factor (s : List S) (i : P) (f g h : Row S) (d : S → P) :
    step i (read s f d) (read s g d) (read s h d) =
    read s (fun c => step i (f c) (g c) (h c)) d := by
  simp only [step,read_add,read_scale]

def removeSeed (x : S) (ls : List (List S)) :=
  nextSheet (isolate x ls).2 (isolate x ls).1

theorem remove_sound {x : S} {ls rest : List (List S)} {m : Nat}
    (h : ∀ a ∈ ls, a.Nodup) (g : removeSeed x ls = some (m,rest))
    (s : List S) (d : S → Nat) (e : d x = m) :
    m + ls.length = rest.length + 2 ∧ doubled (x::s) ls d = doubled s rest d := by
  obtain ⟨a,b⟩ := next_rule g
  rw [isolate_size] at a
  refine ⟨a,?_⟩
  rw [doubled,doubled,read,read_factor]
  congr 1
  funext c
  simp only [isolate_gates _ _ h,step_scale]
  rw [prodQ,cupShift,e]
  exact b c

def sweep : List S → List (List S) → Option (S → Nat)
  | [], ls => if ls.isEmpty then some (fun _ => 0) else none
  | x::s, ls =>
    if ls.all (fun a => decide a.Nodup) then
      match removeSeed x ls with
      | none => none
      | some (m,rest) => (sweep s rest).map fun d => fun e => if e = x then m else d e
    else none

omit [DecidableEq S] in
theorem uses_match (s : List S) {a b : S → Nat} (h : ∀ i ∈ s, a i = b i) :
    timesUsed s a = timesUsed s b := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [timesUsed,timesUsed,h _ List.mem_cons_self,
      ih (fun j m => h j (List.mem_cons_of_mem _ m))]

theorem sweep_sound (s : List S) (hs : s.Nodup) {ls : List (List S)} {d : S → Nat}
    (h : sweep s ls = some d) : degreeZero s ls d ∧ doubled s ls d = 1 := by
  induction s generalizing ls d with
  | nil =>
    cases ls with
    | nil => exact ⟨rfl,rfl⟩
    | cons a l => simp [sweep] at h
  | cons x s ih =>
    obtain ⟨n,p⟩ := List.nodup_cons.mp hs
    rw [sweep] at h
    split at h
    next nod =>
      cases g : removeSeed x ls with
      | none => simp [g] at h
      | some z =>
        obtain ⟨m,r⟩ := z
        rw [g] at h
        obtain ⟨k,w,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨t,u⟩ := ih p w
        have ok : ∀ a ∈ ls, a.Nodup :=
          fun a z => of_decide_eq_true (List.all_eq_true.mp nod a z)
        let f : S → Nat := fun e => if e = x then m else k e
        have e : f x = m := by simp [f]
        have y : ∀ i ∈ s, f i = k i :=
          fun i a => by simp [f,show i ≠ x from fun l => n (l ▸ a)]
        obtain ⟨a,b⟩ := remove_sound ok g s f e
        change degreeZero (x::s) ls f ∧ doubled (x::s) ls f = 1
        constructor
        · rw [degreeZero,timesUsed,List.length_cons,e,uses_match _ y]
          rw [degreeZero] at t
          omega
        rw [b,← u,doubled,doubled]
        apply read_congr
        intro i b
        rw [cupShift,cupShift,y i b]
    next => cases h

theorem sweep_certificate {s : List S} (hs : s.Nodup) {ls : List (List S)}
    {E : Type} {fs : List (Star E)} {label : E → List S} (k : fits fs label ls = true)
    {d : S → Nat} (h : sweep s ls = some d) :
    degreeZero s ls d ∧ doubled s ls d = 1 ∧ ∃ c, Proper fs c := by
  obtain ⟨g,t⟩ := sweep_sound _ hs h
  obtain ⟨c,e⟩ := nonzero_gates s ls d (by rw [t]; exact one_nz)
  exact ⟨g,t,_,fits_proper k e⟩

end Xinghan.Marked
