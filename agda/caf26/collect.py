"""Read the fixed GitHub Actions window again, printing jobs.tsv to stdout."""
import json
import subprocess

BASE = 'repos/trbarbour/cleap/actions'
WINDOW = '2027-01-01T23:00:00Z..2027-01-02T05:10:25Z'


def get(path):
    return json.loads(subprocess.check_output(['gh', 'api', f'{BASE}/{path}&per_page=100']))


def collect():
    runs = get(f'runs?created={WINDOW}')
    if runs['total_count'] != 46 or len(runs['workflow_runs']) != 46:
        raise ValueError('window changed')
    for run in runs['workflow_runs']:
        run_id = run['id']
        jobs = get(f'runs/{run_id}/jobs?filter=all')
        if len(jobs['jobs']) != jobs['total_count'] or run['conclusion'] != 'success':
            raise ValueError(run_id)
        for job in jobs['jobs']:
            if job['run_attempt'] != 1 or job['conclusion'] not in ('success', 'skipped'):
                raise ValueError(job['id'])
            if job['conclusion'] == 'success':
                print(run_id, run['created_at'], job['id'], job['name'],
                      job['created_at'], job['started_at'], job['completed_at'], sep='\t')


if __name__ == '__main__':
    collect()
