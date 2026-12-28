import FifteenEliminate

/-!
任意长的圆、二边形、三角形、四边形插入。
每次生出一个新圆盘时接零、一或两条旧线，三角形不改变线性因子表。
此处输入为已经分解好的线性式，嵌入与分解存在性另见说明。
-/

namespace Xinghan.Marked
open Q

variable {S : Type}

def surround (x : S) (arms ls : List (List S)) :=
  arms.map (fun l => x::l) ++ ls

def LiveFilm (s : List S) (ls : List (List S)) (d : S → Nat) [DecidableEq S] :=
  s.Nodup ∧ used s ls ∧ degreeZero s ls d ∧ doubled s ls d = 1

theorem surround_used {x : S} {s : List S} {l a : List (List S)}
    (h : used s l) (e : used s a) : used (x::s) (surround x a l) := by
  intro r m i b
  rcases List.mem_append.mp m with j|j
  · obtain ⟨v,k,rfl⟩ := List.mem_map.mp j
    rcases List.mem_cons.mp b with rfl|g
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (e _ k i g)
  exact List.mem_cons_of_mem _ (h _ j i b)

variable [DecidableEq S]

def newDots (x : S) (m : Nat) (d : S → Nat) := fun i => if i = x then m else d i

theorem gates_off {x : S} {s : List S} (hx : x ∉ s) {l : List (List S)}
    (h : used s l) (c : S → P) (t : P) : gates l (put x t c) = gates l c := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [gates,gates,wire_off r (fun a => hx (h r List.mem_cons_self x a)),
        ih (fun a b => h a (List.mem_cons_of_mem _ b))]

theorem surround_show {x : S} {s : List S} (hx : x ∉ s) {l a : List (List S)}
    (h : used s l) (e : used s a) (c : S → P) (t : P) :
    gates (surround x a l) (put x t c) = gates l c * exposed t a c := by
  induction a with
  | nil =>
    rw [show surround x [] l = l from rfl, gates_off hx h,exposed,mul1]
  | cons r a ih =>
    rw [show surround x (r::a) l = (x::r)::surround x a l from rfl,gates,wire,put_at,
        wire_off r (fun w => hx (e r List.mem_cons_self x w)),
        ih (fun v b => e v (List.mem_cons_of_mem _ b)),exposed,← massoc,prodQ _ (gates _ _),massoc]

omit [DecidableEq S] in
theorem exposed_small {a : List (List S)} (k : a.length ≤ 2) (c : S → P) :
    weigh (2-a.length) a c = 1 := by
  match a with
  | [] => rfl
  | [r] =>
    change step .b _ _ _ = 1
    simp only [exposed,mul1,one_exposed]
  | [r,t] =>
    change step .a _ _ _ = 1
    simp only [exposed,mul1,two_exposed]
  | _::_::_::_ => simp at k

theorem grow_live {x : S} {s : List S} {a l : List (List S)} {d : S → Nat}
    (o : LiveFilm s l d) (hx : x ∉ s) (e : used s a) (b : a.length ≤ 2) :
    LiveFilm (x::s) (surround x a l) (newDots x (2-a.length) d) := by
  obtain ⟨n,t,h,v⟩ := o
  have y : ∀ i ∈ s, newDots x (2-a.length) d i = d i := by
    intro i m
    exact ite_eq_right (fun z : i = x => hx (z ▸ m))
  refine ⟨List.nodup_cons.mpr ⟨hx,n⟩,surround_used t e,?_,?_⟩
  · rw [degreeZero,timesUsed,uses_match s y,List.length_cons,surround,List.length_append,List.length_map]
    rw [degreeZero] at h
    rw [show newDots x (2-a.length) d x = 2-a.length by simp [newDots]]
    omega
  rw [doubled,read,read_factor]
  rw [← v,doubled]
  have same (c : S → P) :
      step (cupShift (newDots x (2-a.length) d) x)
      (gates (surround x a l) (put x .z c))
      (gates (surround x a l) (put x .a c))
      (gates (surround x a l) (put x .b c)) = gates l c := by
    simp only [surround_show hx t e,step_scale]
    rw [cupShift, show newDots x (2-a.length) d x = 2-a.length by simp [newDots]]
    change gates l c * weigh (2-a.length) a c = _
    rw [exposed_small b,mul1]
  simp only [same]
  apply read_congr
  intro i m
  rw [cupShift,cupShift,y i m]

inductive Petal : List S → List (List S) → (S → Nat) → Prop
  | empty : Petal [] [] (fun _ => 0)
  | grow {x : S} {s : List S} {a l : List (List S)} {d : S → Nat}
      (old : Petal s l d) (hx : x ∉ s) (e : used s a) (b : a.length ≤ 2) :
      Petal (x::s) (surround x a l) (newDots x (2-a.length) d)

theorem petal_live {s : List S} {l : List (List S)} {d : S → Nat}
    (p : Petal s l d) : LiveFilm s l d := by
  induction p with
  | empty => exact ⟨List.nodup_nil,(by intro _ h; cases h),rfl,rfl⟩
  | grow _ h e b ih => exact grow_live ih h e b

theorem petal_certificate {s : List S} {l : List (List S)} {d : S → Nat}
    {E : Type} {fs : List (Star E)} {label : E → List S} (k : fits fs label l = true)
    (p : Petal s l d) : degreeZero s l d ∧ doubled s l d = 1 ∧ ∃ c, Proper fs c := by
  obtain ⟨_,_,g,t⟩ := petal_live p
  obtain ⟨c,e⟩ := nonzero_gates s l d (by rw [t]; exact one_nz)
  exact ⟨g,t,_,fits_proper k e⟩

end Xinghan.Marked
