import FifteenFrameMask

/-!
投影只需保持四个无比较方向的读数，另保持编号 6 的表中任意两份记录的差。给每道真实问题分配一个且仅一个计价类别。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

inductive Shadow (n : Nat) where
  | point (i : Fin n) (m : Mask)
  | bridge (q : Link)
  | constant (g : Quiet → Bool)

def calm (a : Quiet) (w : Word n) : Shadow n → Bool
  | .point i m => m.value a (w i)
  | .bridge _ => false
  | .constant g => g a

def wide (w : Word n) : Shadow n → Bool
  | .bridge q => ask w q
  | _ => false

def Compatible (v : Word n → Face → Bool) (p : Shadow n) :=
  (∀ (a : Quiet) (w : Word n), v (state a w).2 (image a)=calm a w p) ∧
  (∀ x y, (v x 6 ^^ v y 6)=(wide (diff x y) p))

/-- In the sixth chart a one-position query may be constant or signed. -/
theorem single_link (i : Fin n) (v : Bool → Bool) :
    ∃ q, ∀ x y : Word n, (v (x i) ^^ v (y i))=ask (diff x y) q := by
  by_cases b : v false=v true
  · refine ⟨(0,0),fun x y => ?_⟩
    have s (t) : v t=v true := by cases t <;> simp [b]
    simp [s,ask]
  refine ⟨(0,i.val+1),fun x y => ?_⟩
  rw [local_read]
  simp only [diff]
  cases x i <;> cases y i <;>
    generalize v false=r at * <;> generalize v true=t at * <;>
    cases r <;> cases t <;> first | rfl | contradiction

theorem one_shadow (i : Fin n) (k : Core) (s : Bool) :
    ∃ p, Compatible (fun w f => signs f k (w i ^^ s)) p := by
  by_cases h : 18≤k.val
  · refine ⟨.point i (mask k h s),fun a w => upper k h a (w i) s,fun x y => ?_⟩
    dsimp only
    rw [mute k h _ (y i ^^ s)]
    simp [wide]
  obtain ⟨q,r⟩ := single_link i (fun t => signs 6 k (t ^^ s))
  exact ⟨.bridge q,fun a w => lower k (by omega) a _,r⟩

theorem two_shadow (i j : Fin n) (u v : Bool) :
    Compatible (fun w f => grid f (arm (w i ^^ u)) (arm (w j ^^ v)))
      (.bridge (i.val+1,j.val+1)) := by
  constructor
  · intro a w
    simp [gate,quiet_off,calm]
  intro x y
  have h : parity 6=true := by decide
  simp only [gate,h,wide,ask,wire_letter,diff]
  cases x i <;> cases x j <;> cases y i <;> cases y j <;> cases u <;> cases v <;> rfl

theorem fixed_shadow (k l : Core) :
    Compatible (n:=n) (fun _ f => grid f k l) (.constant (fun a => grid (image a) k l)) := by
  exact ⟨fun _ _ => rfl,fun x y => by simp [wide]⟩

theorem pair_shadow (a b : Tag n) :
    ∃ p, Compatible (fun w f => grid f (ref w a) (ref w b)) p := by
  cases a with
  | fixed k =>
    cases b with
    | fixed l => exact ⟨_,fixed_shadow k l⟩
    | swap i s => exact one_shadow i k s
  | swap i u =>
    cases b with
    | fixed k =>
      simp only [ref]
      have h : (fun (w : Word n) f => grid f (selectArm (4:Core) 8 (w i ^^ u)) k)=
          (fun w f => signs f k (w i ^^ u)) := by
        funext w f; exact symmetric _ _ _
      rw [h];exact one_shadow i k u
    | swap j v => exact ⟨_,two_shadow i j u v⟩

theorem projection (q : Query n) :
    ∃ p, Compatible (fun w f => read (f,w) q) p := by
  simp only [read,matches_site];exact pair_shadow _ _

end Xinghan.Marked.Contact.Span.Echo.Compass
