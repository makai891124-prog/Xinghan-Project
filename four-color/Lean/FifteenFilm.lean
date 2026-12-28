import FifteenCup

/-!
把圆盘种子与拉链的线性式接到原图的每个端口。
兼容性检查只比较边名和模二线性式，不输入任何着色。
-/

namespace Xinghan.Marked
open Q

variable {S E : Type}

theorem wire_join (l r : List S) (c : S → P) : wire (l++r) c = wire l c + wire r c := by
  induction l with
  | nil => simp [wire]
  | cons i l ih => rw [List.cons_append,wire,wire,ih,assocQ]

theorem gate_member {ls : List (List S)} {c : S → P} (h : gates ls c ≠ 0)
    {l : List S} (m : l ∈ ls) : wire l c ≠ 0 := by
  induction ls with
  | nil => simp at m
  | cons t ls ih =>
    rw [gates] at h
    rcases List.mem_cons.mp m with rfl|m
    · intro k; rw [k,zero_mul] at h; exact h rfl
    exact ih (by intro k; rw [k,mul0] at h; exact h rfl) m

def unpack : Q → P
  | .dark => .z
  | .exp i => i

theorem exp_unpack {x : Q} (t : x ≠ 0) : exp (unpack x) = x := by
  cases x with
  | dark => exact False.elim (t rfl)
  | exp i => rfl

variable [DecidableEq S]

def toggleSeed (i : S) (l : List S) := if i ∈ l then l.erase i else i::l

def cancelSeeds (l : List S) : List S := l.foldr toggleSeed []

theorem erase_wire {i : S} (l : List S) (h : i ∈ l) (c : S → P) :
    wire (l.erase i) c = exp (c i) + wire l c := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    by_cases t : j = i
    · subst j; rw [List.erase_cons_head,wire,← assocQ,doubleQ,zero_add]
    rw [List.erase_cons_tail (by simpa using t),wire,wire,ih ((List.mem_cons.mp h).resolve_left (Ne.symm t)),
      ← assocQ,plusQ (exp (c j)),assocQ]

theorem cancel_wire (l : List S) (c : S → P) : wire (cancelSeeds l) c = wire l c := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change wire (toggleSeed i (cancelSeeds l)) c = _
    rw [wire]
    unfold toggleSeed
    split
    next h => rw [erase_wire _ h,ih]
    rw [wire,ih]

def usable (ls : List (List S)) (l : List S) := decide (l.length = 1 ∨ l ∈ ls)

def fits (fs : List (Star E)) (label : E → List S) (ls : List (List S)) :=
  fs.all fun v =>
    let a := label v.1
    let b := label v.2.1
    let c := label v.2.2
    usable ls a && usable ls b && usable ls c && (cancelSeeds (a++b++c)).isEmpty

theorem usable_live {ls : List (List S)} {c : S → P} (h : gates ls c ≠ 0) {l : List S}
    (m : usable ls l = true) : wire l c ≠ 0 := by
  rcases of_decide_eq_true m with e|e
  · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp e
    rw [wire,wire,add0]
    exact exp_nz _
  exact gate_member h e

theorem fits_proper {fs : List (Star E)} {label : E → List S} {ls : List (List S)}
    (k : fits fs label ls = true) {c : S → P} (h : gates ls c ≠ 0) :
    Proper fs (fun e => unpack (wire (label e) c)) := by
  intro v hv
  have t := List.all_eq_true.mp k v hv
  simp only [Bool.and_eq_true,List.isEmpty_iff] at t
  obtain ⟨⟨⟨a,b⟩,f⟩,z⟩ := t
  rw [passes,exp_unpack (usable_live h a),exp_unpack (usable_live h b),
      exp_unpack (usable_live h f),← wire_join,← wire_join,← cancel_wire,z]
  rfl

theorem nonzero_gates (s : List S) (ls : List (List S)) (d : S → Nat)
    (t : doubled s ls d ≠ 0) : ∃ c, gates ls c ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have h : gates ls = fun _ => 0 := funext fun c =>
    Classical.byContradiction fun u => no ⟨c,u⟩
  apply t
  rw [doubled,h,read_zero]

/-- Arithmetic certificate. The separate movie/embedding argument is in foam.md. -/
theorem film_certificate {fs : List (Star E)} {label : E → List S} {ls : List (List S)}
    {s : List S} {d : S → Nat}
    (hs : s.Nodup) (u : used s ls) (h : degreeZero s ls d) (k : fits fs label ls = true)
    (a : coefficient s ls d = 1) : doubled s ls d = 1 ∧ ∃ b, Proper fs b := by
  have t := (closed_coefficient s hs ls u d h).trans a
  obtain ⟨c,e⟩ := nonzero_gates s ls d (by rw [t]; exact one_nz)
  exact ⟨t,_,fits_proper k e⟩

end Xinghan.Marked
