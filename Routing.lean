import Frontier

namespace PC90318.Graph.Local12
open Orth Fast
variable {T U S : List Nat} {a b : Nat} {r : Nat → Nat}

theorem Same.transferNeeded (o : Order r) (e : Same (S.map (rename r)) T) (rel : Needed S) :
    Needed T := by
  rcases rel with ⟨c,mc,m⟩|u
  · exact .inl ⟨_,(e _).mp (List.mem_map.mpr ⟨c,mc,rfl⟩),(o.popEq c).trans m⟩
  · exact .inr ((e.sizeTransfer o (· ≤ 8)).mp u)

theorem transportStep (o : Order r) (e : Same (T.map (rename r)) U)
    (v : Verified U (rename r a)) (_lo : b < 4096) (m : bit 0 b)
    (even : pop b % 2 = 0) (n : pop b ≠ 2) (d : Orth.dot b a = 1)
    (rel : Needed (T.map (reflect (b ^^^ a))))
    (least : ∀ c ∈ T.map (reflect (b ^^^ a)), pop c ≠ 2 → pop b ≤ pop c) :
    Listed extended (T.map (reflect (b ^^^ a))) := by
  have eq := Same.reverse (a := a) (b := b) o e
  apply Listed.pull o eq
  obtain ⟨W,ok⟩ := v
  apply certifySound ok (rename r b)
  refine inSet (o.enc.bound b) ((o.mark _).trans m) ?_ ?_ ((o.scalar _ _).trans d)
    (eq.transferNeeded o rel) ?_
  · rw [o.popEq];exact even
  · rw [o.popEq];exact n
  · apply (eq.sizeTransfer o (fun k => k ≠ 2 → pop (rename r b) ≤ k)).mp
    rw [o.popEq];exact least

abbrev Job := List Nat × Nat

def jobs : List Job := frontier.flatMap (fun T =>
  (T.filter (fun a => fast a == 2)).map (fun a => (T,a)))

theorem jobMem (t : T ∈ frontier) (ma : a ∈ T) (p : pop a = 2) : (T,a) ∈ jobs :=
  List.mem_flatMap.mpr ⟨T,t,List.mem_map.mpr
    ⟨a,List.mem_filter.mpr ⟨ma,by simp [fastEq,p]⟩,rfl⟩⟩

def Complete (A : List Job) : Prop := ∀ j ∈ A, Verified j.1 j.2

theorem consJob {A : List Job} (v : Verified T a) (c : Complete A) :
    Complete ((T,a) :: A) := by
  intro j m
  rcases List.mem_cons.mp m with rfl|u
  · exact v
  · exact c j u

theorem joinJobs {A B : List Job} (u : Complete A) (v : Complete B) :
    Complete (A ++ B) := by
  intro j m;exact (List.mem_append.mp m).elim (u _) (v _)

def route (A : List Job) (j : Job) (p : Nat × Nat) :=
  ordered (decode p.1) &&
  match A[p.2]? with
  | none => false
  | some k => rename (decode p.1) j.2 == k.2 && sameB (j.1.map (rename (decode p.1))) k.1

def routes (A : List Job) : List Job → List (Nat × Nat) → Bool
  | [], [] => true
  | j :: J, p :: P => route A j p && routes A J P
  | _, _ => false

theorem routeAt {A J : List Job} {P : List (Nat × Nat)} (ok : routes A J P)
    {j : Job} (m : j ∈ J) : ∃ p, route A j p := by
  induction J generalizing P with
  | nil => simp at m
  | cons k K ih =>
    cases P with
    | nil => contradiction
    | cons p P =>
      rw [routes,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨_,ok.1⟩
      · exact ih ok.2 u

theorem closureByRoutes {A : List Job} {P : List (Nat × Nat)}
    (ok : routes A jobs P) (done : Complete A) : Closed extended := by
  apply closedOfFrontier;intro T t a ma pa b lo m ev ne d R rel least
  obtain ⟨p,h⟩ := routeAt ok (jobMem t ma pa)
  rw [route,Bool.and_eq_true] at h
  have o := orderOf h.1
  cases u : A[p.2]? with
  | none => rw [u] at h;simp at h
  | some k =>
    rw [u] at h
    obtain ⟨e,s⟩ := (Bool.and_eq_true _ _).mp h.2
    have eq : rename (decode p.1) a = k.2 := eq_of_beq e
    have v := done k (List.mem_of_getElem? u)
    rw [← eq] at v
    exact transportStep o (sameOf s) v lo m ev ne d rel least

#print axioms closureByRoutes
end PC90318.Graph.Local12


