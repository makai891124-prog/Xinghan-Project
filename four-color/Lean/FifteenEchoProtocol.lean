import FifteenEchoPort
import FifteenEchoChain
import FifteenEchoChords

/-!
把标准的异或实验与真实的两点提问逐步互换。即使允许在整张图上任取一对实边，仍然不能越过下界。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

def inspect (w : Word n) (q : Query n) := measure true w q.1 q.2

def implement (n : Nat) (q : Link) : Query n := (pin n q.1,pin n q.2)
theorem realize (w : Word n) (q : Link) : inspect w (implement n q) = !ask w q :=
  true_pair w q

theorem express (r : Query n) : ∃ (q : Link) (s : Bool), ∀ w,
    inspect w r = (ask w q ^^ s) := by
  obtain ⟨q,s,_,a⟩ := reduction_all true r.1 r.2
  exact ⟨q,s,a⟩

def advance (c : Spent n) (r : Query n) (u : Bool) := fun w =>
  c w + if inspect w r=u then 0 else 1

inductive Plan : Nat → Spent n → Prop where
  | done {t c} (h : ∀ x y, c x ≤ 1 → c y ≤ 1 → x=y) : Plan t c
  | query {t c} (r : Query n) (h : ∀ u, Plan t (advance c r u)) : Plan (t+1) c

theorem transfer {c : Spent n} {t} : Plan t c ↔ Solves t c := by
  constructor
  · intro a
    induction a with
    | done h => exact Solves.done h
    | @query t c r _ ih =>
      obtain ⟨q,s,p⟩ := express r
      apply Solves.query q
      intro u
      have g : step c q u=advance c r (u ^^ s) := by
        funext w
        simp [advance,p,step]
      rw [g];exact ih _
  intro a
  induction a with
  | done h => exact Plan.done h
  | @query t c q _ ih =>
    apply Plan.query (implement n q)
    intro u
    have g : advance c (implement n q) u=step c q (!u) := by
      funext w
      simp only [advance,realize,step]
      cases u <;> cases ask w q <;> rfl
    rw [g];exact ih _

theorem physical_time (n t : Nat) : Plan (n:=n) t (fun _ => 0) ↔ 2^n*(t+1)≤2^t := by
  rw [transfer];exact exact_one _ _

def separation_on (e : Nat) (r : List (Query n)) :=
  ∀ x y : Word n, x≠y → 2*e+1 ≤
    (r.map (fun f => (inspect x f ^^ inspect y f).toNat)).sum

theorem physical_schedule (e t : Nat) :
    (∃ r : List (Query n), separation_on e r ∧ r.length≤t) ↔
    (∃ s, unique_read n e s ∧ s.length≤t) := by
  constructor
  · rintro ⟨r,q,l⟩
    have p (rs : List (Query n)) : ∃ s, List.length s=rs.length ∧ ∀ x y,
        hits (diff x y) s=(rs.map (fun f => (inspect x f ^^ inspect y f).toNat)).sum := by
      induction rs with
      | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
      | cons a rs ih =>
        obtain ⟨s,h,g⟩ := ih
        obtain ⟨u,b,k⟩ := express a
        refine ⟨u::s,by simp [h],fun x y => ?_⟩
        simp only [hits,g,List.map_cons,List.sum_cons,two_links,k]
        cases b <;> simp
    obtain ⟨s,u,b⟩ := p r
    refine ⟨s,(distance_iff _ _).mpr ?_,u ▸ l⟩
    intro w d
    have a := b w (zero n)
    rw [show diff w (zero n)=w from by funext i;simp [diff,zero]] at a
    rw [a]; exact q _ _ d
  rintro ⟨s,h,k⟩
  refine ⟨s.map (implement n),?_,by simpa⟩
  intro x y a
  apply Nat.le_trans ((distance_iff _ _).mp h (diff x y) (fun d => a ((diff_zero _ _).mp d)))
  suffices g : ∀ l : List Link, hits (diff x y) l =
      ((l.map (implement n)).map (fun f => (inspect x f ^^ inspect y f).toNat)).sum from Nat.le_of_eq (g s)
  intro l
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [hits,two_links,ih,List.map_cons,List.sum_cons,realize]
    cases ask x u <;> cases ask y u <;> rfl

theorem physical_fixed {e} (u : 0<n) (v : 0<e) (t : Nat) :
    (∃ r : List (Query n), separation_on e r ∧ r.length≤t) ↔ (n+1)*e+(n+2)/2 ≤ t := by
  rw [physical_schedule,fixed_exact u v]

end Xinghan.Marked.Contact.Span.Echo
