"""Second window, including completed and overlapping work through the cutoff."""
import json
import sys
from collections import Counter

sys.dont_write_bytecode = True
from collect import get
from observe import HERE, Job, seconds, read, checked_measures, summary, agda

END = '2027-01-02T10:48:31Z'
WINDOW = '2027-01-02T05:10:26Z..' + END


def fetch(runs, jobs):
    assert len(runs) == 24
    for r in runs:
        data = jobs(r['id'])
        assert len(data['jobs']) == data['total_count']
        for j in data['jobs']:
            if j['conclusion'] == 'skipped' or not j['started_at'] or j['started_at'] > END:
                continue
            done = j['completed_at']
            state = j['conclusion'] if done and done <= END else 'open'
            print(r['id'], r['created_at'], j['id'], j['name'], j['created_at'],
                  j['started_at'], min(done or END, END), state, j['run_attempt'], sep='\t')


def repeat():
    runs = read()
    states = Counter()
    added = set()
    for line in (HERE / 'repeat.tsv').read_text().splitlines():
        r, t, j, name, a, b, c, state, attempt = line.split('\t')
        job = Job(r, seconds(t), j, name, seconds(a), seconds(b), seconds(c))
        assert job.origin <= job.ready <= job.start <= job.end
        assert attempt == '1'
        if agda(job):
            assert state == 'success'
        states[state] += 1
        runs[r].append(job)
        added.add(r)
    assert len(added) == 24
    print('Second window', states)
    rows = checked_measures(runs)
    summary([row for row in rows if row[2] in added])
    print('Combined')
    summary(rows)


if __name__ == '__main__':
    if sys.argv[1:] == ['fetch']:
        fetch(get(f'runs?created={WINDOW}')['workflow_runs'],
              lambda i: get(f'runs/{i}/jobs?filter=all'))
    else:
        repeat()
